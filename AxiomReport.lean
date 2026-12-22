import Lean
import DimSumTest

/-!
Extra diagnostic for the standalone package. The headline checks in
DimSumTest print the dependencies of particular results. This inspects
all declarations in the imported package modules, including clients.
-/

open Lean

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
    if let .axiomInfo _ := ci then axs := axs.push name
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

run_cmd do
  let env ← getEnv
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut roots : NameSet := {}
  let mut impls : Array Name := #[]
  let mut found : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`DimSum).isPrefixOf mod || (`DimSumTest).isPrefixOf mod do continue
    for info in data.constants do
      decls := decls + 1
      if info.type.hasSorry || ((info.value? true).any Expr.hasSorry) then
        logError m!"placeholder in {info.name}"
      if info.isTheorem then thms := thms + 1
      if info.isTheorem || (`Rocq.dimsum).isPrefixOf info.name then
        roots := roots.insert info.name
      if info.isUnsafe then
        impls := impls.push info.name
      else
        for ax in ← collectAxioms info.name do
          unless found.contains ax do found := found.push ax
          unless #[`Classical.choice,`propext,`Quot.sound].contains ax do
            logError m!"unexpected axiom {ax} in {info.name}"
  unless thms > 0 && roots.size > thms do throwError "missing theorem or alias roots"
  logicalClosure env roots
  logInfo m!"Unsafe compiled entries for review {impls}"
  logInfo m!"{decls} compiled declarations, {thms} theorems, axioms {found}"
