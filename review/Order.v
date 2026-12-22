From dimsum.core Require Import base.
From dimsum.examples Require Import rec compiler.codegen.
Open Scope Z_scope.
Open Scope string_scope.

Definition blocks := ({[ProvBlock 1; ProvBlock 0; ProvBlock (-1)]} : gset prov).
Definition ints := ({[0;1;2;3;4;5;6;7]} : gset Z).
Definition numbered := (fresh_map blocks (∅ : gset prov)).
Import cr2a_codegen.
Definition places : gmap string place :=
  <["PC" := PStack 0]> (<["R30" := PStack 1]>
   (<["R0" := PReg "SP"]> (<["SP" := PStack 2]> ∅))).

Example key_order :
  elements blocks = [ProvBlock (-1); ProvBlock 1; ProvBlock 0] := eq_refl.
Example chosen_names :
  map_to_list numbered = [(ProvBlock (-1), ProvBlock 0);
    (ProvBlock 1, ProvBlock 1); (ProvBlock 0, ProvBlock 2)] := eq_refl.
Example int_order : elements ints = [7; 5; 3; 6; 4; 2; 1; 0] := eq_refl.
Example bool_order : elements ({[true;false]} : gset bool) = [false;true] := eq_refl.
Example place_names : (map_to_list places).*1 = ["SP"; "R30"; "R0"; "PC"] := eq_refl.
Example slots : s_stack_places places = [2; 1; 0]%N := eq_refl.
