(* Inspect a compiled, trusted DimSum checkout with Rocq 9.2.
   The vernacular command asks the library for access to Qed proofs. *)
open Names
open Declarations

let internal = String.starts_with ~prefix:"dimsum."
let name gr = Libnames.string_of_path (Nametab.path_of_global gr)

(* Closed first-order example data, plus maps of assembly instructions.
   Keep the syntax of the latter because register actions are functions. *)
let atom term =
  match Constr.kind term with
  | Const (c, _) -> Constant.to_string c
  | Ind (i, _) -> name (GlobRef.IndRef i)
  | Construct (k, _) -> name (GlobRef.ConstructRef k)
  | _ -> ""

let is_example n ty =
  List.mem n [
    "dimsum.examples.coroutine.yield_swap_reg";
    "dimsum.examples.iris.rec_to_asm.asm_fn_prologue";
    "dimsum.examples.iris.rec_to_asm.asm_fn_epilogue";
    "dimsum.examples.iris.rec_to_asm.asm_fn";
  ] ||
  let f, args = Constr.decompose_app ty in
  match atom f, args with
  | "Corelib.Init.Datatypes.list", [|elt|] ->
      List.mem (atom elt) ["Stdlib.Strings.String.string"; "dimsum.examples.asm.deep_asm_instr"]
  | ("Corelib.Numbers.BinNums.Z" | "dimsum.examples.rec.fndef" |
     "dimsum.examples.compiler.linear_rec.lexpr" |
     "stdpp.gmap.gset" | "stdpp.gmap.gmap"), _ -> true
  | _ -> false

let program out n body =
  let put = output_string out in
  let rec emit t =
    match Constr.kind t with
    | App (f, args) ->
        put "("; emit f; Array.iter (fun a -> put " "; emit a) args; put ")"
    | Rel i -> Printf.fprintf out "#%d" i
    | Lambda (_, _, e) -> put "(fun "; emit e; put ")"
    | LetIn (_, v, _, e) -> put "(let "; emit v; put " "; emit e; put ")"
    | Cast (e, _, _) -> emit e
    | Sort _ -> put "@sort"
    | Prod (_, a, b) -> put "(@forall "; emit a; put " "; emit b; put ")"
    | _ ->
        let s = atom t in
        if s = "" then failwith ("unsupported term in " ^ n);
        put s in
  put n; put "\t"; emit body; put "\n"

let examples env ~opaque_access path =
  Out_channel.with_open_text path (fun out ->
    Environ.fold_constants (fun c cb () ->
      let n = Constant.to_string c in
      if String.starts_with ~prefix:"dimsum.examples." n && is_example n cb.const_type then
        match Global.body_of_constant_body opaque_access cb with
        | Some (e, _, _) -> program out n e
        | _ -> failwith ("missing example body " ^ n)) env ())

(* Include implicit arguments, types inside lambdas, primitive projections
   and the inductive discriminated by each case expression. *)
let references term =
  let seen = ref GlobRef.Set_env.empty in
  let add gr = seen := GlobRef.Set_env.add gr !seen in
  let rec visit t =
    (match Constr.kind t with
     | Const (c, _) -> add (ConstRef c)
     | Ind (i, _) -> add (IndRef i)
     | Construct (k, _) -> add (ConstructRef k)
     | Case (ci, _, _, _, _, _, _) -> add (IndRef ci.ci_ind)
     | Proj (p, _, _) -> add (ConstRef (Projection.constant p))
     | _ -> ());
    Constr.iter visit t in
  visit term;
  let collect gr acc =
    let n = match gr with GlobRef.ConstRef c -> Constant.to_string c | _ -> name gr in
    if internal n then n :: acc else acc in
  String.concat " " (GlobRef.Set_env.fold collect !seen [])

(* Record syntactically visible sort-valued arguments. The number is
   the arity of the family. Do not normalize arbitrary definitions. *)
let proposition s = Sorts.is_prop s || Sorts.is_sprop s

let families ty =
  let rec arg arity t =
    match Constr.kind t with
    | Prod (_, _, cod) -> arg (arity + 1) cod
    | LetIn (_, _, _, b) -> arg arity b
    | Cast (v, _, _) -> arg arity v
    | Sort s -> [string_of_int arity ^ if proposition s then "P" else "T"]
    | _ -> [] in
  let rec go t =
    match Constr.kind t with
    | Prod (_, dom, cod) -> arg 0 dom @ go cod
    | LetIn (_, _, _, b) -> go b
    | Cast (v, _, _) -> go v
    | _ -> [] in
  String.concat "," (go ty)

let inspect ~opaque_access =
  let env = Global.env () in
  let path = Sys.getenv "DIMSUM_PROGRAMS" in
  if path <> "" then examples env ~opaque_access path;
  Out_channel.with_open_text (Sys.getenv "DIMSUM_ROCQ") (fun out ->
    let emit ?ind n kind ty body =
      let uses = match body with None -> "" | Some t -> references t in
      let proof = match Constr.kind (Retyping.get_type_of_constr env ty) with
        | Sort s -> proposition s
        | _ -> failwith ("expected a sort for " ^ n) in
      Printf.fprintf out "%s\t%s\t%b\t%b\t%s\t%s\t%s\n" n kind proof
        (match ind with Some s -> proposition s | None -> false)
        (families ty) (references ty) uses in
    Environ.fold_constants (fun c cb () ->
      let n = Constant.to_string c in
      if internal n then (
        let body = Global.body_of_constant_body opaque_access cb in
        let kind, value = match cb.const_body, body with
          | OpaqueDef _, Some (e, _, _) -> "Qed", Some e
          | Def _, Some (e, _, _) -> "Def", Some e
          | Undef _, None -> "Axiom", None
          | _ -> failwith ("No logical body available for " ^ n) in
        emit n kind cb.const_type value)) env ();
    Environ.fold_inductives (fun m mb () ->
      if internal (MutInd.to_string m) then
        Array.iteri (fun i packet ->
          let ind = (m, i) in
          emit ~ind:packet.mind_sort (name (GlobRef.IndRef ind)) "Ind" packet.mind_user_arity None;
          Array.iteri (fun j typ ->
            emit (name (GlobRef.ConstructRef (ind, j + 1))) "Ctor" typ None)
            packet.mind_user_lc) mb.mind_packets) env ())

let () =
  let open Vernacextend in
  static_vernac_extend ~plugin:(Some "dimsum-review.plugin")
    ~command:"DimSumReferences" ~classifier:(fun ~atts:_ _ -> classify_as_query)
    ~ignore_kw:false ?entry:None
    [TyML (false, TyTerminal ("DimSumReferences", TyNil),
      (fun ?loc:_ ~atts () ->
        Attributes.unsupported_attributes atts;
        Vernactypes.vtopaqueaccess inspect),
      None)]
