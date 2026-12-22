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

/-- Match the direct arrow spines in dependencies.ml. Include the five
    universe abbreviations, which are parsing notation at the Rocq pin. -/
private partial def family (e : Expr) (arity : Nat := 0) : Option String :=
  match e with
  | .forallE _ _ b _ => family b (arity + 1)
  | .letE _ _ _ b _ | .mdata _ b => family b arity
  | .sort u => some (toString arity ++ if u.isZero then "P" else "T")
  | .const n _ =>
    if (`DimSum.universes).isPrefixOf n then some (toString arity ++ "T") else none
  | _ => none

private partial def families (e : Expr) : List String :=
  match e with
  | .forallE _ d b _ => (family d).toList ++ families b
  | .letE _ _ _ b _ | .mdata _ b => families b
  | _ => []

open Lean.Meta in
/-- Look through reducible abbreviations on the Lean side, including
    output parameter wrappers and aliases for higher-order relations. -/
private def familiesReducible (e : Expr) : MetaM (List String) := withReducible do
  forallTelescopeReducing e fun xs _ => do
    let mut out := #[]
    for x in xs do
      if let some sort ← forallTelescopeReducing (← inferType x) fun ys b => do
        let .sort u ← whnf b | return none
        return some (toString ys.size ++ if u.isZero then "P" else "T")
      then out := out.push sort
    return out.toList

run_meta do
  let env ← getEnv
  let some path ← IO.getEnv "DIMSUM_LEAN" | throwError "use review/compare.py"
  let mut proofs : NameSet := {}
  let mut predicates : NameSet := {}
  let mut expanded : NameMap (List String) := {}
  for (n, ci) in env.constants do
    unless (`Rocq.dimsum).isPrefixOf n do continue
    let some value := ci.value? true | throwError "missing alias body {n}"
    let .const t _ := value | throwError "unexpected alias body {n}"
    let some target := env.find? t | throwError "missing target {t}"
    expanded := expanded.insert t (← familiesReducible target.type)
    if ← Meta.isProp target.type then proofs := proofs.insert t
    if ← Meta.forallTelescopeReducing target.type fun _ result => do
        return (← Meta.whnf result).isProp then predicates := predicates.insert t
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
          toJson (predicates.contains n), toJson (families ci.type),
          toJson (refs env ci.type), toJson body, toJson (expanded.find? n)]).compress
