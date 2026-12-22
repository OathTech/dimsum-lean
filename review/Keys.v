(* Compare the same keys with Keys.lean. *)
From dimsum.core Require Import base.
From dimsum.examples Require Import rec.
Open Scope Z_scope.
Open Scope string_scope.

Example block_zero : encode (ProvBlock 0) = 2%positive := eq_refl.
Example block_one : encode (ProvBlock 1) = 4%positive := eq_refl.
Example block_negative : encode (ProvBlock (-1)) = 6%positive := eq_refl.
Example empty_static : encode (ProvStatic "" 0) = 7%positive := eq_refl.
Example positive_static : encode (ProvStatic "f" 1) = 141369%positive := eq_refl.
Example negative_static : encode (ProvStatic "f" (-2)) = 141421%positive := eq_refl.
Example byte_static :
  encode (ProvStatic (String.String (Ascii.ascii_of_nat 255)
    (String.String (Ascii.ascii_of_nat 0) "")) (-1)) = 8589978303%positive := eq_refl.
Example offset : encode (ProvBlock 5, (-2)) = 306%positive := eq_refl.
Example byte_key : encode (Ascii.ascii_of_nat 255) = 511%positive := eq_refl.
Example byte_list : encode [Ascii.ascii_of_nat 0] = 393216%positive := eq_refl.
Example nul_string : encode (String.String (Ascii.ascii_of_nat 0) "") = 256%positive := eq_refl.
Example pc_key : encode "PC" = 82768%positive := eq_refl.
Example ns_key : encode ([1;2;15]%positive) = 26815%positive := eq_refl.

Example block_roundtrip (p : prov) : decode (encode p) = Some p := decode_encode _.
Example loc_roundtrip (l : loc) : decode (encode l) = Some l := decode_encode _.
Example string_roundtrip (s : string) : decode (encode s) = Some s := decode_encode _.
