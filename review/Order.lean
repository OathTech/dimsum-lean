import DimSum.Examples.Compiler.Codegen

/-! Compare Order.v. Storage uses ordered trees, enumeration uses the positive codes. -/
open DimSum DimSum.Examples Iris.Std

def blocks : GSet Prov := LawfulSet.ofList [ProvBlock 1, ProvBlock 0, ProvBlock (-1)]
def ints : GSet Int := LawfulSet.ofList [0,1,2,3,4,5,6,7]
def numbered : GMap Prov Prov := fresh_map blocks (∅ : GSet Prov)

example : Stdpp.elements blocks = [ProvBlock (-1),ProvBlock 1,ProvBlock 0] := rfl
example : Stdpp.map_to_list numbered = [(ProvBlock (-1),ProvBlock 0),
    (ProvBlock 1,ProvBlock 1),(ProvBlock 0,ProvBlock 2)] := rfl
example : Stdpp.elements ints = [7,5,3,6,4,2,1,0] := rfl
example : Stdpp.elements (LawfulSet.ofList [true,false] : GSet Bool) = [false,true] := rfl

open cr2a_codegen
local prefix:max "ι" => Ident.ofString

def places : GMap Ident Place :=
  <[ι"PC" := PStack 0]> (<[ι"R30" := PStack 1]>
    (<[ι"R0" := PReg ι"SP"]> (<[ι"SP" := PStack 2]> ∅)))

example : (Stdpp.map_to_list places).map Prod.fst = [ι"SP",ι"R30",ι"R0",ι"PC"] := rfl
example : s_stack_places places = [2,1,0] := rfl
