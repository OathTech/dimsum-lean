import DimSum.Examples.Rec

/-! Compare the same keys with Keys.v. All concrete comparisons reduce in the kernel. -/

open Pos.Countable

-- The stock Iris-Lean signed encoding stays available outside DimSum's scope.
example : (encode (1 : Int)).toNat = 3 := rfl

open DimSum DimSum.Examples

example : (encode (ProvBlock 0)).toNat = 2 := rfl
example : (encode (ProvBlock 1)).toNat = 4 := rfl
example : (encode (ProvBlock (-1))).toNat = 6 := rfl
example : (encode (ProvStatic [] 0)).toNat = 7 := rfl
example : (encode (ProvStatic (Ident.ofString "f") 1)).toNat = 141369 := rfl
example : (encode (ProvStatic (Ident.ofString "f") (-2))).toNat = 141421 := rfl
example : (encode (ProvStatic [255,0] (-1))).toNat = 8589978303 := rfl
example : (encode (ProvBlock 5,(-2 : Int))).toNat = 306 := rfl
example : (encode (255 : UInt8)).toNat = 511 := rfl
example : (@encode (List UInt8) Pos.instCountableList [0]).toNat = 393216 := rfl
example : (encode ([0] : Ident)).toNat = 256 := rfl
example : (encode (Ident.ofString "PC")).toNat = 82768 := rfl
example : (encode ([Pos.xH, .xO .xH, .xI (.xI (.xI .xH))])).toNat = 26815 := rfl

example (p : Prov) : decode (encode p) = some p := decode_encode _
example (l : Loc) : decode (encode l) = some l := decode_encode _
example (s : Ident) : decode (encode s) = some s := decode_encode _
