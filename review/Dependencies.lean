import Lean
import DimSum

/-! The review needs access to opaque proofs and private helpers. Read
the complete module data without exposing anything new to clients. -/

open Lean

private def spelling (n : Name) := n.toString (escape := false)

private def kind : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .axiomInfo _ => "axiom"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def refs (env : Environment) (e : Expr) : Array String := Id.run do
  let mut ns := #[]
  for n in e.getUsedConstants do
    if let some idx := env.getModuleIdxFor? n then
      if (`DimSum).isPrefixOf env.header.moduleNames[idx.toNat]! then
        ns := ns.push (spelling n)
  return ns

run_meta do
  let env ← getEnv
  let some path ← IO.getEnv "DIMSUM_LEAN" | throwError "use review/compare.py"
  let mut proofs : NameSet := {}
  for (n, ci) in env.constants do
    unless (`Rocq.dimsum).isPrefixOf n do continue
    let some value := ci.value? true | throwError "missing alias body {n}"
    let .const t _ := value | throwError "unexpected alias body {n}"
    let some target := env.find? t | throwError "missing target {t}"
    if ← Meta.isProp target.type then proofs := proofs.insert t
  IO.FS.withFile path .write fun out => do
    for mod in env.header.moduleNames, data in env.header.moduleData do
      unless (`DimSum).isPrefixOf mod do continue
      let deps := data.imports.filterMap fun i =>
        if (`DimSum).isPrefixOf i.module then some (spelling i.module, i.isExported) else none
      out.putStrLn (toJson (spelling mod, deps)).compress
      -- Two clients can generate the same equation lemma. Use the
      -- declaration selected by the combined environment.
      for n in data.constNames do
        let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"no owner for {n}"
        unless env.header.moduleNames[i.toNat]! == mod do continue
        let some ci := env.find? n | throw <| IO.userError s!"missing declaration {n}"
        let body := ((ci.value? true).map (refs env)).getD #[]
        out.putStrLn (Json.arr #[
          toJson (spelling ci.name), toJson (kind ci), toJson (proofs.contains n),
          toJson (refs env ci.type), toJson body]).compress
