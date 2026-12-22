import Lean
import DimSumTest

/-!
Extra diagnostic for the standalone package. The headline checks in
DimSumTest print the dependencies of particular results. This inspects
all declarations in the imported package modules, including clients.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut impls : Array Name := #[]
  let mut found : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`DimSum).isPrefixOf mod || (`DimSumTest).isPrefixOf mod do continue
    for info in data.constants do
      decls := decls + 1
      if info.type.hasSorry || ((info.value? true).any Expr.hasSorry) then
        logError m!"placeholder in {info.name}"
      if info.isTheorem then thms := thms + 1
      if info.isUnsafe then
        impls := impls.push info.name
      else
        for ax in ← collectAxioms info.name do
          unless found.contains ax do found := found.push ax
          unless #[`Classical.choice,`propext,`Quot.sound].contains ax do
            logError m!"unexpected axiom {ax} in {info.name}"
  logInfo m!"Unsafe compiled entries for review {impls}"
  logInfo m!"{decls} compiled declarations, {thms} theorems, axioms {found}"
