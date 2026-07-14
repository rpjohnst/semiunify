type typ =
  | Var of var ref
  | Fun of typ * typ
and var =
  | Unbound of (int, typ) Hashtbl.t
  | Link of typ

let newvar () = Var (ref (Unbound (Hashtbl.create 0)))

let rec inst is = function
  | Var {contents = Link t} -> inst is t
  | Var {contents = Unbound _} as y when List.memq y is -> failwith "extended occurs check"
  | Var {contents = Unbound _} -> newvar ()
  | Fun (l, r) -> Fun ((inst is l), (inst is r))

(* extended occurs check:
   types must not contain their own (transitive) instances *)
(* todo: make this less naive *)
let rec insts i u acc = match u with
  | Var {contents = Link y} -> insts i y acc
  | Var {contents = Unbound r} as y when not (List.memq y acc) ->
      Hashtbl.fold insts r (y::acc)
  | _ -> acc

let rec occurs x = function
  | Var y when x == y -> failwith "occurs check"
  | Var {contents = Link t} -> occurs x t
  | Var {contents = Unbound _} -> ()
  | Fun (l, r) -> occurs x l; occurs x r

let rec semiunify i t u = match (t, u) with
  (* resolve solved variables *)
  | (Var {contents = Link t}, u)
  | (t, Var {contents = Link u}) -> semiunify i t u

  (* unify the right hand sides of x <= t and x <= u *)
  | (Var {contents = Unbound r}, u) ->
    begin
      try unify (Hashtbl.find r i) u
      with Not_found -> Hashtbl.add r i u
    end

  (* instantiate the left hand side of t <= y *)
  | (t, Var {contents = Unbound r}) ->
      let v = inst (insts i u []) t in
      semiunify i t v;
      unify u v

  (* decompose type constructors *)
  | (Fun (tl, tr), Fun (ul, ur)) ->
      semiunify i tl ul;
      semiunify i tr ur

and unify t u =
  if t == u then ()
  else match (t, u) with
  (* resolve solved variables *)
  | (Var {contents = Link t}, u)
  | (t, Var {contents = Link u}) -> unify t u

  (* solve x = t and any x < u *)
  | (Var ({contents = Unbound r} as x), t)
  | (t, Var ({contents = Unbound r} as x)) ->
      occurs x t;
      x := Link t;
      Hashtbl.iter (fun i u -> semiunify i t u) r

  (* decompose type constructors *)
  | (Fun (tl, tr), Fun (ul, ur)) ->
      unify tl ul;
      unify tr ur