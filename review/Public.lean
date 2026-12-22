module

meta import Lean
import DimSum

/-! Resolve each alias target in a client with an ordinary import. -/
open Lean

run_meta do
  let some f ← IO.getEnv "DIMSUM_PUBLIC" | throwError "use review/compare.py"
  let env ← getEnv
  let mut count : Nat := 0
  let mut exposed : Nat := 0
  for line in ← IO.FS.lines f do
    let [k, s] := line.splitOn "\t" | throwError "expected kind and name"
    let n := (s.splitOn ".").foldl Name.str .anonymous
    let r ← resolveGlobalConstNoOverload (mkIdent n)
    unless n == r do throwError "resolved {n} as {r}"
    let some i := env.find? r | throwError "missing {r}"
    if k == "def" then
      if i.value?.isNone then throwError "definition hidden for {r}"
      exposed := exposed + 1
    count := count + 1
  if count == 0 then throwError "empty public interface"
  logInfo m!"Resolved {count} qualified declarations including {exposed} exposed definitions"
