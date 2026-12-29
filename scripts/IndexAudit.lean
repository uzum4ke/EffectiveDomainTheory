import EffectiveDomainTheory
import EffectiveTopos.Topos.GlobalAdjunction
import EffectiveTopos.Topos.Sheafification

/-!
# The index audit

Run with `lake env lean scripts/IndexAudit.lean` from the root of the repository, after
`lake build`. It reads the [index](../docs/standalone-index.md) and checks it against the library
and against [`statement-map.tsv`](../docs/statement-map.tsv), the list of every label of the
manuscript with its number. `scripts/statement_map.py --check` checks that list against the source.
The run fails if a check below fails.

* **Labels.** Every numbered statement and display of the manuscript has a row, with its number.
  Every label of the index is in the manuscript.

* **Names.** Every backticked name of the index is a constant, matched as a suffix of its full
  name, or a module; the rest is notation, which the report lists. A name with a namespace in a
  table must resolve. A constant followed by a module
  in parentheses must be declared in that module. The index gives the file name of a module; no two
  modules share one.
* **Folders.** No module outside `Extensions` imports one of `Extensions`.
* **Rows.** A complete row names a constant in its Lean column. An open row names the milestones
  that close it, such as `R3` or `R5, R9`; the report counts them. A complete row whose model is
  `Eff` names a constant stated about `Eff`: its type mentions `K₁`
  (`TuringMachine.nativeAlgebra`), directly or through the definitions of the library it uses.
* **Axioms.** Lean's `collectAxioms` runs on every constant of the library and on every constant
  the index names. An independent walk through the bodies of the whole library repeats the
  library check. Only `propext`, `Classical.choice` and `Quot.sound` may occur.
* **Instances.** The structure that the generic rows assume has an instance in `Eff`. These are
  the `example`s at the end, which fail to elaborate otherwise.

The two upstream modules that the root does not import are imported here, so the names the index
cites from them resolve.
-/

open Lean Elab Command

namespace IndexAudit

/-- A piece of a cell: a backticked span, or a parenthesized remark that contains no code. -/
inductive Item where
  | code (s : String)
  | paren (s : String)

/-- Drop the spaces at both ends. -/
def trim (cs : List Char) : List Char :=
  ((cs.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

/-- The cells of a table row, split at the bars outside backticks. -/
def cells (line : String) : Array String := Id.run do
  let cs := trim line.toList
  let cs := (cs.drop 1).take (cs.length - 2)
  let mut out : Array String := #[]
  let mut cur : List Char := []
  let mut code := false
  for ch in cs do
    if ch == '`' then code := !code
    if ch == '|' && !code then
      out := out.push (String.ofList (trim cur.reverse))
      cur := []
    else
      cur := ch :: cur
  return out.push (String.ofList (trim cur.reverse))

/-- The backticked spans of a text, and its parenthesized remarks without code, in order. -/
def items (text : String) : Array Item := Id.run do
  let mut out : Array Item := #[]
  let mut inCode := false
  let mut buf : List Char := []
  let mut depth := 0
  let mut pbuf : List Char := []
  let mut ptick := false
  for ch in text.toList do
    if inCode then
      if ch == '`' then
        out := out.push (.code (String.ofList buf.reverse))
        inCode := false
        buf := []
      else
        buf := ch :: buf
    else if ch == '`' then
      inCode := true
      if depth > 0 then ptick := true
    else if ch == '(' then
      if depth > 0 then pbuf := ch :: pbuf
      depth := depth + 1
    else if ch == ')' && depth > 0 then
      depth := depth - 1
      if depth == 0 then
        if !ptick then out := out.push (.paren (String.ofList (trim pbuf.reverse)))
        pbuf := []
        ptick := false
      else
        pbuf := ch :: pbuf
    else if depth > 0 then
      pbuf := ch :: pbuf
  return out

/-- A span that could be a Lean name: two characters at least, no spaces and none of the symbols
of notation. A single letter, such as `P`, is notation. -/
def isIdent (s : String) : Bool :=
  s.length ≥ 2 && s.toList.all fun ch =>
    !ch.isWhitespace && !"()=→⊣≅≤<>⋙∘,:≪⇒↦∃∀⊗{}[]|+/\\^*`#$&".toList.contains ch

/-- The hierarchical name written `a.b.c`. -/
def toName (s : String) : Name := Id.run do
  let mut n := Name.anonymous
  let mut cur : List Char := []
  for ch in s.toList do
    if ch == '.' then
      n := .str n (String.ofList cur.reverse)
      cur := []
    else
      cur := ch :: cur
  return .str n (String.ofList cur.reverse)

/-- `t` is a suffix of `c`, component by component. -/
def isSuffix (t c : Name) : Bool :=
  let tc := t.components
  let cc := c.components
  tc.length ≤ cc.length && cc.drop (cc.length - tc.length) == tc

/-- The module that declares `c`. -/
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Preference among several constants with the same suffix: this library, then upstream, then
Mathlib and core. -/
def tier (env : Environment) (c : Name) : Nat :=
  let m := moduleOf env c
  if (`EffectiveDomainTheory).isPrefixOf m then 0
  else if (`EffectiveTopos).isPrefixOf m then 1 else 2

/-- The constant that fixes the model: the verified machine algebra, whose absolute relative
algebra is `K₁`. -/
def marker : Name := `EffectiveTopos.Computability.TuringMachine.nativeAlgebra

/-- Whether a constant of this library or upstream mentions `K₁`, in its type or, for a
definition, in its value, directly or through other such constants. -/
partial def fixesEff (env : Environment) (c : Name) : StateM (Std.HashMap Name Bool) Bool := do
  if c == marker then return true
  if let some b := (← get)[c]? then return b
  modify (·.insert c false)
  let r ← if tier env c ≥ 2 then pure false else
    match env.find? c with
    | some ci =>
      let deps := ci.type.getUsedConstants ++
        (match ci with
         | .defnInfo v => v.value.getUsedConstants
         | _ => #[])
      deps.anyM (fixesEff env)
    | none => pure false
  modify (·.insert c r)
  return r

/-- Whether the statement of `c` is about `Eff`: its type mentions `K₁`. -/
def statedInEff (env : Environment) (c : Name) : StateM (Std.HashMap Name Bool) Bool :=
  match env.find? c with
  | some ci => ci.type.getUsedConstants.anyM (fixesEff env)
  | none => pure false

/-- The tables of the index. -/
inductive Table where
  | statement
  | display
  | running
  deriving BEq

/-- One row of a table of the index. -/
structure Row where
  line : Nat
  labels : Array String
  number : String
  model : String
  remaining : String
  lean : String
  table : Table

/-- The milestones that an open row names, or `none` if the cell does not name milestones. -/
def milestones (s : String) : Option (List String) :=
  let ms := (s.splitOn ",").map fun m => String.ofList (trim m.toList)
  let ok (m : String) : Bool :=
    match m.toList with
    | 'R' :: ds => !ds.isEmpty && ds.all Char.isDigit
    | _ => false
  if ms.all ok then some ms else none

/-- One line of the statement map: labels, number and kind. -/
structure Entry where
  labels : Array String
  number : String
  kind : String

/-- The lines of the statement map after its two header lines. -/
def readMap (text : String) : Array Entry :=
  ((text.splitOn "\n").drop 2).toArray.filterMap fun l =>
    match l.splitOn "\t" with
    | labels :: number :: kind :: _ =>
      some { labels := (labels.splitOn ";").toArray, number, kind }
    | _ => none

end IndexAudit

open IndexAudit in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := env.header.moduleNames
  let text ← IO.FS.readFile "docs/standalone-index.md"
  let lines := (text.splitOn "\n").toArray
  let mut failures : Array String := #[]
  -- The rows of the tables.
  let mut rows : Array Row := #[]
  let mut header : Array String := #[]
  let mut prose : Array (Nat × String) := #[]
  for h : i in [0:lines.size] do
    let l := lines[i]
    if l.startsWith "| Label" then
      header := cells l
    else if l.startsWith "| `" && !header.isEmpty then
      let cs := cells l
      if cs.size != header.size then
        failures := failures.push
          s!"line {i + 1}: {cs.size} cells, but the header has {header.size}"
      let col (name : String) : String :=
        match header.findIdx? (· == name) with
        | some j => cs.getD j ""
        | none => ""
      rows := rows.push
        { line := i + 1, number := cs.getD 1 "", model := col "Model",
          labels := (items (cs.getD 0 "")).filterMap fun
            | .code s => some s
            | .paren _ => none
          remaining := col "Remaining", lean := col "Lean",
          table := if header.contains "Claim" then .running
            else if header.contains "Model" then .statement else .display }
    else
      unless l.startsWith "|" do
        header := #[]
        prose := prose.push (i + 1, l)
  -- The labels and numbers of the manuscript.
  let map := readMap (← IO.FS.readFile "docs/statement-map.tsv")
  let heading (e : Entry) : Bool := ["part", "section", "subsection"].contains e.kind
  let mut byLabel : Std.HashMap String Entry := {}
  for e in map do
    for l in e.labels do byLabel := byLabel.insert l e
  let mut covered : Std.HashSet String := {}
  for r in rows do
    if r.labels.isEmpty then failures := failures.push s!"line {r.line}: no label"
    for l in r.labels do
      match byLabel[l]? with
      | none => failures := failures.push s!"line {r.line}: `{l}` is not a label of the manuscript"
      | some e =>
        let right := match r.table with
          | .statement => !heading e && e.kind != "display"
          | .display => e.kind == "display"
          | .running => heading e
        let number := if r.table == .running then "§" ++ e.number else e.number
        if !right then
          failures := failures.push s!"line {r.line}: `{l}` is a {e.kind}, in the wrong table"
        else if r.number != number then
          failures := failures.push
            s!"line {r.line}: `{l}` is numbered {number}, but the row says {r.number}"
        else covered := covered.insert l
  let numbered := map.filter (!heading ·)
  for e in numbered do
    for l in e.labels do
      unless covered.contains l do
        failures := failures.push s!"{e.kind} {e.number} `{l}` has no row"
  IO.println s!"numbered items of the manuscript {numbered.size}; labels with a row \
    {(numbered.flatMap (·.labels)).toList.countP covered.contains} of \
    {(numbered.flatMap (·.labels)).size}"
  -- Every backticked name of the index.
  let mut tokens : Std.HashSet Name := {}
  for r in rows do
    for it in items r.lean do
      if let .code s := it then
        if isIdent s then tokens := tokens.insert (toName s)
  for (_, l) in prose do
    for it in items l do
      if let .code s := it then
        if isIdent s then tokens := tokens.insert (toName s)
  let mut need : Std.HashMap String (Array Name) := {}
  for t in tokens.toList do
    if let .str _ s := t then need := need.insert s ((need.getD s #[]).push t)
  -- Match them against every constant of the environment.
  let mut found : Std.HashMap Name (Array Name) := {}
  for i in [0:mods.size] do
    for c in env.header.moduleData[i]!.constNames do
      if let .str _ s := c then
        if let some ts := need[s]? then
          unless c.isInternal do
            for t in ts do
              if isSuffix t c then found := found.insert t ((found.getD t #[]).push c)
  let best (t : Name) : Array Name :=
    let cs := found.getD t #[]
    let m := cs.foldl (fun m c => min m (tier env c)) 3
    cs.filter (tier env · == m)
  let moduleSuffix (t : Name) : Bool := mods.any (isSuffix t ·)
  let mut symbols : Std.HashSet Name := {}
  for t in tokens.toList do
    if (found.getD t #[]).isEmpty && !moduleSuffix t then symbols := symbols.insert t
  let size (t : Table) : Nat := (rows.filter (·.table == t)).size
  IO.println s!"rows {rows.size} (statements {size .statement}, displays {size .display}, running \
    text {size .running}); backticked names {tokens.size}; constants \
    {(tokens.toList.filter fun t => !(found.getD t #[]).isEmpty).length}; not constants or modules \
    {symbols.size}"
  IO.println s!"not constants or modules: {symbols.toList.map (·.toString)}"
  -- The index names a library module by its file name, which is unique across the folders.
  let library : Array Name := mods.filter fun m => (`EffectiveDomainTheory).isPrefixOf m
  let mut byFile : Std.HashMap String Name := {}
  for m in library do
    let file := m.getString!
    if let some m' := byFile[file]? then
      failures := failures.push s!"two modules named {file}: {m'} and {m}"
    byFile := byFile.insert file m
  let libraryModule (p : String) : Name := byFile.getD p .anonymous
  -- The library does not depend on its extensions.
  let extensions := `EffectiveDomainTheory.Extensions
  let mut inExtensions := 0
  for i in [0:mods.size] do
    let m := mods[i]!
    if extensions.isPrefixOf m then inExtensions := inExtensions + 1
    else if (`EffectiveDomainTheory).isPrefixOf m && m != `EffectiveDomainTheory then
      for imp in env.header.moduleData[i]!.imports do
        if extensions.isPrefixOf imp.module then
          failures := failures.push s!"{m} imports the extension {imp.module}"
  IO.println s!"library modules {library.size}, of which extensions {inExtensions}"
  -- Rows: complete or with a milestone, with a constant, with module attributions that match.
  let mut incomplete := 0
  let mut byMilestone : Std.HashMap String Nat := {}
  let mut empty : Array String := #[]
  let mut mismatched : Array String := #[]
  let mut indexed : Std.HashSet Name := {}
  for r in rows do
    if r.remaining != "—" then
      incomplete := incomplete + 1
      match milestones r.remaining with
      | some ms => for m in ms do byMilestone := byMilestone.insert m (byMilestone.getD m 0 + 1)
      | none =>
        failures := failures.push
          s!"line {r.line} {r.number}: open, but names no milestone: {r.remaining}"
    let mut pending : Array Name := #[]
    let mut nConst := 0
    for it in items r.lean do
      match it with
      | .code s =>
        if isIdent s then
          let t := toName s
          -- A hierarchical name in the table must resolve.
          if t.components.length ≥ 2 && symbols.contains t then
            failures := failures.push s!"line {r.line} {r.number}: `{t}` is not a declaration"
          unless (found.getD t #[]).isEmpty do
            nConst := nConst + 1
            pending := pending.push t
            for c in best t do indexed := indexed.insert c
      | .paren p =>
        let m : Name :=
          if p.startsWith "upstream " then
            toName ("EffectiveTopos." ++ String.ofList (p.toList.drop 9))
          else libraryModule p
        if mods.contains m then
          for t in pending do
            unless (found.getD t #[]).any (moduleOf env · == m) do
              mismatched := mismatched.push s!"line {r.line} {r.number}: `{t}` is not in {m} \
                but in {(best t).map (moduleOf env ·)}"
          pending := #[]
    if nConst == 0 && r.remaining == "—" then empty := empty.push s!"line {r.line} {r.number}"
  IO.println s!"open rows {incomplete}, by milestone: \
    {(byMilestone.toArray.qsort (·.1 < ·.1)).toList}"
  IO.println s!"complete rows without a constant {empty.size}"
  failures := failures ++ empty.map (· ++ ": complete, but names no declaration") ++ mismatched
  IO.println s!"module attributions that do not match {mismatched.size}"
  for m in mismatched do IO.println s!"  {m}"
  -- Rows whose model is `Eff`.
  let mut cache : Std.HashMap Name Bool := {}
  let mut effRows := 0
  let mut notEff : Array String := #[]
  let mut withEff := 0
  for r in rows do
    let mut stated := false
    for it in items r.lean do
      if let .code s := it then
        if isIdent s then
          for c in best (toName s) do
            let (b, cache') := (statedInEff env c).run cache
            cache := cache'
            if b then stated := true
    if stated && r.table == .statement then withEff := withEff + 1
    if r.model.startsWith "Eff" && r.remaining == "—" then
      effRows := effRows + 1
      unless stated do notEff := notEff.push s!"line {r.line} {r.number}"
  IO.println s!"statement rows naming a constant stated in Eff {withEff}"
  IO.println s!"complete rows with model Eff {effRows}; without a constant stated in Eff \
    {notEff.size}"
  failures := failures ++ notEff.map (· ++ ": model Eff, but no declaration stated in Eff")
  -- Axioms by Lean's `collectAxioms`.
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tally (cs : Array Name) : CommandElabM (Std.HashMap String Nat × Array Name) := do
    let mut dist : Std.HashMap String Nat := {}
    let mut odd : Array Name := #[]
    for c in cs do
      let axs ← collectAxioms c
      let key := toString (axs.toList.map (·.toString))
      dist := dist.insert key (dist.getD key 0 + 1)
      if axs.any (!standard.contains ·) then odd := odd.push c
    return (dist, odd)
  let mut constants : Array Name := #[]
  for i in [0:mods.size] do
    if (`EffectiveDomainTheory).isPrefixOf mods[i]! then
      constants := constants ++ env.header.moduleData[i]!.constNames
  let (dLib, oLib) ← tally constants
  IO.println s!"collectAxioms on the {constants.size} constants of the library: \
    {dLib.toList}; outside the standard three: {oLib}"
  let (dIdx, oIdx) ← tally indexed.toList.toArray
  IO.println s!"collectAxioms on the {indexed.size} constants the index names: \
    {dIdx.toList}; outside the standard three: {oIdx}"
  -- An independent walk through the bodies of the whole library.
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut stack : Array Name := constants
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      if ci matches .axiomInfo _ then axioms := axioms.insert c
      stack := stack ++ ci.type.getUsedConstants
      match ci with
      | .defnInfo v => stack := stack ++ v.value.getUsedConstants
      | .thmInfo v => stack := stack ++ v.value.getUsedConstants
      | .opaqueInfo v => stack := stack ++ v.value.getUsedConstants
      | .inductInfo v => stack := stack ++ v.ctors.toArray
      | _ => pure ()
  IO.println s!"walk through the bodies: {seen.size} constants reachable; axioms \
    {axioms.toList.map (·.toString)}"
  for c in oLib ++ oIdx do failures := failures.push s!"`{c}` uses an axiom outside the standard three"
  for a in axioms.toList do
    unless standard.contains a do failures := failures.push s!"axiom `{a}` is reachable"
  unless failures.isEmpty do
    throwError "the index audit fails:\n{"\n".intercalate failures.toList}"
  IO.println "every check passes"

/-! ## The structure the generic rows assume, in `Eff` -/

section EffInstances

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open EffectiveTopos EffectiveTopos.Computability EffectiveTopos.Realizability
open EffectiveTopos.RealizabilityObject EffectiveTopos.Partiality EffectiveDomainTheory

local notation "K₁" => TuringMachine.nativeAlgebra.absolute

/-- `Eff` is regular. -/
noncomputable example : Regular (RealizabilityObject.{0, 0} K₁) := inferInstance

/-- `Eff` is cartesian closed. -/
noncomputable example : MonoidalClosed (RealizabilityObject.{0, 0} K₁) := inferInstance

/-- `Eff` has pullbacks. -/
noncomputable example : HasPullbacks (RealizabilityObject.{0, 0} K₁) := inferInstance

/-- `Eff` has enough regular projectives. -/
noncomputable example : EnoughRegularProjectives (RealizabilityObject.{0, 0} K₁) :=
  Relative.enoughRegularProjectives

/-- The Rosolini `Σ` of `Eff` is a dominance. -/
example := Relative.rosoliniDominance.{0, 0} (p := K₁)

/-- It is the native `Σ`, the semidecidable truth values. -/
example := NativeComparison.sigmaTruth_native.{0}

/-- The numerals are a Rosolini object for it, and overt. -/
example := Relative.isRosolini.{0, 0} (p := K₁)

example := Relative.modelNumerals_overt.{0, 0} (p := K₁)

/-- `⊥ ∈ Σ`. -/
example := Relative.bot_mem_sigma.{0, 0} (p := K₁)

/-- `K₁` realizes the register programs. -/
example := NativeComparison.registerRealization

/-- The hypothesis `[Nontrivial A]` that several rows name holds in `K₁`, whose carrier is `ℕ`. -/
example : Nontrivial ℕ := inferInstance

/-- The object `2` of decidable truth values is `1 + 1` in `Eff`. -/
noncomputable example := Relative.twoCoproduct.{0, 0} (p := K₁)

/-- The slices of `Eff` and its inverse diagrams are cartesian closed, and the topos of trees over
`Eff` has a subobject classifier. -/
noncomputable example (S : RealizabilityObject.{0, 0} K₁) : MonoidalClosed (Over S) :=
  Slice.monoidalClosed RealizabilityObject.truthRepresentation S

noncomputable example (X : RealizabilityObject.{0, 0} K₁) :
    MonoidalClosed (InverseDiagram (Relative.modelNumerals.{0, 0} K₁) X) :=
  InverseDiagram.monoidalClosed RealizabilityObject.truthRepresentation X _

noncomputable example (X : RealizabilityObject.{0, 0} K₁) :=
  InverseDiagram.truthRepresentation X (Relative.modelNumerals.{0, 0} K₁)
    RealizabilityObject.truthRepresentation

/-- The comparison of the two ideal monads. -/
noncomputable example (X : RealizabilityObject.{0, 0} K₁) :=
  letI := InverseDiagram.monoidalClosed RealizabilityObject.truthRepresentation X
    (Relative.modelNumerals.{0, 0} K₁)
  letI := fun S : RealizabilityObject.{0, 0} K₁ =>
    Slice.monoidalClosed RealizabilityObject.truthRepresentation S
  InverseDiagram.kappaHom RealizabilityObject.truthRepresentation X
    (Relative.modelNumerals.{0, 0} K₁) (Relative.sigmaTruth.{0, 0} K₁)

end EffInstances
