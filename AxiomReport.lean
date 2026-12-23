import Lean
import DimSumTest

/-!
Extra diagnostic for the standalone package. The headline checks in
DimSumTest print the dependencies of particular results. This inspects
all declarations in the imported package modules, including clients.
-/

open Lean

/-- Compare the source trees with the actual imports of DimSumTest. An
unimported file would otherwise escape this audit. -/
private def checkCoverage (env : Environment) (dir : System.FilePath) : IO Unit := do
  for root in [`DimSum, `DimSumTest] do
    let imported := env.header.moduleNames.filter (root.isPrefixOf ·)
    unless imported.contains root do throw (IO.userError s!"missing root module {root}")
    for file in ← (dir / root.toString).walkDir do
      if file.extension != some "lean" then continue
      let mod ← moduleNameOfFileName file (some dir)
      unless imported.contains mod do
        throw (IO.userError s!"{mod} is outside the audit. Import it and rebuild {root}")
    for mod in imported do
      let file := modToFilePath dir mod "lean"
      unless ← file.pathExists do throw (IO.userError s!"no source for imported module {mod}")
    IO.println s!"{root} covers {imported.size} source modules including its root"

private def standard (n : Name) : Bool :=
  #[`Classical.choice,`propext,`Quot.sound].contains n

/-- Inspect the complete logical closure of all theorem and upstream
alias names, including imported code. Runtime overrides on these names
are reported separately from the axioms used by the kernel. -/
private def logicalClosure (env : Environment) (roots : NameSet) : IO Unit := do
  let mut seen := roots
  let mut work := roots.toList
  let mut runtime : Array String := #[]
  let mut axs : Array Name := #[]
  while let name :: more := work do
    work := more
    let some ci := env.find? name | throw (IO.userError s!"missing {name}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"unsafe or partial declaration in logical closure {name}")
    if let .axiomInfo _ := ci then
      unless standard name do throw (IO.userError s!"unexpected axiom {name} in logical closure")
      axs := axs.push name
    if isExtern env name then runtime := runtime.push s!"extern {name}"
    if let some target := Compiler.getImplementedBy? env name then
      runtime := runtime.push s!"implemented_by {name} → {target}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do
        seen := seen.insert dep
        work := dep :: work
  IO.println s!"Logical closure of {roots.size} roots includes {seen.size} declarations"
  IO.println s!"Axioms in closure {axs}"
  IO.println s!"Runtime annotations in closure ({runtime.size})"
  for line in runtime.qsort (· < ·) do IO.println line

-- The compiler supplies a separate unsafe implementation of a safe
-- constructor index. Check the compiler metadata in both directions.
private def ctorPair (env : Environment) (index impl : Name) : Bool :=
  (isCtorIdxCore? env index).isSome && impl == index.str "_impl" &&
    Compiler.getImplementedBy? env index == some impl && (env.find? impl).any (·.isUnsafe)

run_cmd do
  let env ← getEnv
  let file : System.FilePath := ← getFileName
  checkCoverage env (file.parent.getD ".")
  let mut entries : Nat := 0
  let mut names : NameSet := {}
  let mut proofs : NameSet := {}
  let mut roots : NameSet := {}
  let mut aliases : NameSet := {}
  let mut variants : Nat := 0
  let mut ctors : Nat := 0
  let mut recursive : Nat := 0
  let mut other : Array String := #[]
  let mut found : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`DimSum).isPrefixOf mod || (`DimSumTest).isPrefixOf mod do continue
    for info in data.constants do
      entries := entries + 1
      let n := info.name
      if info.type.hasSorry || ((info.value? true).any Expr.hasSorry) then
        logError m!"placeholder in {mod} at {n}"
      -- Equation lemmas can be generated independently in several modules.
      -- Check each body, including dependencies on module-private lemmas
      -- that disappear from the version selected by a name lookup.
      let some selected := env.find? n | throwError "missing {n} from {mod}"
      unless info.type == selected.type do throwError "type mismatch for {n} in {mod}"
      if info.value? true != selected.value? true then
        variants := variants + 1
        for dep in info.getUsedConstantsAsSet do roots := roots.insert dep
      if names.contains n then continue
      names := names.insert n
      if info.isTheorem then proofs := proofs.insert n
      if (`Rocq.dimsum).isPrefixOf n then aliases := aliases.insert n
      if info.isTheorem || aliases.contains n then roots := roots.insert n
      if info.isUnsafe then
        if ctorPair env n.getPrefix n then ctors := ctors + 1
        else other := other.push s!"unsafe {n}"
      else
        for ax in ← collectAxioms n do
          unless found.contains ax do found := found.push ax
          unless standard ax do logError m!"unexpected axiom {ax} in {n}"
      if info.isPartial then
        if let some base := Compiler.isUnsafeRecName? n then
          if (env.getModuleIdxFor? base).any (fun i => env.header.moduleNames[i.toNat]! == mod) &&
              (env.find? base).any (fun c => !c.isUnsafe && !c.isPartial) then
            recursive := recursive + 1
          else other := other.push s!"unpaired recursion helper {n}"
        else other := other.push s!"partial {n}"
      if isExtern env n then other := other.push s!"extern {n}"
      if let some target := Compiler.getImplementedBy? env n then
        unless ctorPair env n target do other := other.push s!"implemented_by {n} → {target}"
  unless !proofs.isEmpty && !aliases.isEmpty do throwError "missing theorem or alias roots"
  IO.println s!"{entries} module entries, {names.size} distinct names, {proofs.size} distinct theorem names"
  IO.println s!"Bodies differing from the imported version of the same name {variants}"
  IO.println s!"Compiler helpers in package modules, unsafe ctorIdx {ctors}, partial recursion {recursive}"
  IO.println s!"Other package runtime annotations ({other.size})"
  for line in other.qsort (· < ·) do IO.println line
  IO.println s!"Axioms of safe package declarations {found}"
  logicalClosure env roots
