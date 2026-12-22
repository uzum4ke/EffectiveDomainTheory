import EffectiveDomainTheory
import EffectiveTopos.Topos.GlobalAdjunction
import EffectiveTopos.Topos.Sheafification

/-!
# The index audit (milestone S10)

Run with `lake env lean scripts/IndexAudit.lean` from the root of the repository, after
`lake build`. It reads the [index](../docs/standalone-index.md) and checks it against the library.

* **Names.** Every backticked name of the index is a constant, matched as a suffix of its full
  name, or a module; the rest is notation, which the report lists. A constant followed by a module
  in parentheses must be declared in that module.
* **Rows.** Every row is complete and its Lean column names a constant. A row whose model is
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

/-- One row of a table of the index. -/
structure Row where
  line : Nat
  label : String
  number : String
  model : String
  route : String
  remaining : String
  lean : String
  isDisplay : Bool

end IndexAudit

open IndexAudit in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := env.header.moduleNames
  let text ← IO.FS.readFile "docs/standalone-index.md"
  let lines := (text.splitOn "\n").toArray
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
        IO.println s!"MALFORMED ROW line {i + 1}: {cs.size} cells, header has {header.size}"
      let col (name : String) : String :=
        match header.findIdx? (· == name) with
        | some j => cs.getD j ""
        | none => ""
      rows := rows.push
        { line := i + 1, label := cs.getD 0 "", number := cs.getD 1 "", model := col "Model",
          route := col "Route", remaining := col "Remaining", lean := col "Lean",
          isDisplay := !header.contains "Route" }
    else
      unless l.startsWith "|" do
        header := #[]
        prose := prose.push (i + 1, l)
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
  IO.println s!"rows {rows.size} (statements {(rows.filter (!·.isDisplay)).size}, displays \
    {(rows.filter (·.isDisplay)).size}); backticked names {tokens.size}; constants \
    {(tokens.toList.filter fun t => !(found.getD t #[]).isEmpty).length}; not constants or modules \
    {symbols.size}"
  IO.println s!"not constants or modules: {symbols.toList.map (·.toString)}"
  -- Rows: complete, with a constant, with module attributions that match.
  let mut incomplete := 0
  let mut empty : Array String := #[]
  let mut mismatched : Array String := #[]
  let mut indexed : Std.HashSet Name := {}
  for r in rows do
    if r.remaining != "—" then incomplete := incomplete + 1
    let mut pending : Array Name := #[]
    let mut nConst := 0
    for it in items r.lean do
      match it with
      | .code s =>
        if isIdent s then
          let t := toName s
          unless (found.getD t #[]).isEmpty do
            nConst := nConst + 1
            pending := pending.push t
            for c in best t do indexed := indexed.insert c
      | .paren p =>
        let m : Name :=
          if p.startsWith "upstream " then
            toName ("EffectiveTopos." ++ String.ofList (p.toList.drop 9))
          else toName ("EffectiveDomainTheory." ++ p)
        if mods.contains m then
          for t in pending do
            unless (found.getD t #[]).any (moduleOf env · == m) do
              mismatched := mismatched.push s!"line {r.line} {r.number}: `{t}` is not in {m} \
                but in {(best t).map (moduleOf env ·)}"
          pending := #[]
    if nConst == 0 && !r.isDisplay then empty := empty.push s!"line {r.line} {r.number}"
  IO.println s!"incomplete rows {incomplete}"
  IO.println s!"statement rows without a constant {empty.size}: {empty}"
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
    if stated && !r.isDisplay then withEff := withEff + 1
    if r.model.startsWith "Eff" then
      effRows := effRows + 1
      unless stated do notEff := notEff.push s!"line {r.line} {r.number}"
  IO.println s!"statement rows naming a constant stated in Eff {withEff}"
  IO.println s!"rows with model Eff {effRows}; without a constant stated in Eff {notEff.size}: \
    {notEff}"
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
  let mut library : Array Name := #[]
  for i in [0:mods.size] do
    if (`EffectiveDomainTheory).isPrefixOf mods[i]! then
      library := library ++ env.header.moduleData[i]!.constNames
  let (dLib, oLib) ← tally library
  IO.println s!"collectAxioms on the {library.size} constants of the library: \
    {dLib.toList}; outside the standard three: {oLib}"
  let (dIdx, oIdx) ← tally indexed.toList.toArray
  IO.println s!"collectAxioms on the {indexed.size} constants the index names: \
    {dIdx.toList}; outside the standard three: {oIdx}"
  -- An independent walk through the bodies of the whole library.
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut stack : Array Name := library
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

end EffInstances
