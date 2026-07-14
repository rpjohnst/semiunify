type exp =
  | Var of string
  | Lam of string * exp
  | App of exp * exp
  | Let of string * exp * exp

module Env = Map.Make(String)

let counter = ref 0
let gensym () =
  let n = !counter in
  let () = incr counter in
  n

(*
construct a typing for a term, as a tuple (s, env, t)

s represents the set of not-yet-known monomorphic type variables in scope.
each subsumption constraint t < u comes with an auxiliary s < s, such that
unifying a type with s forces it to be monomorphic in that scope.

[1] Henglein. Polymorphic Type Inference and Semi-Unification.
*)
let rec infer = function
  (*
  s, x:t |- x:u | (s, t) < (s, u)
  *)
  | Var x ->
      let s = Types.newvar () in
      let t = Types.newvar () in
      let u = Types.newvar () in
      let i = gensym () in
      let () = Types.semiunify i s s in
      let () = Types.semiunify i t u in
      (s, Env.singleton x t, u)

  (*
         s, x:t |- m:u
  ---------------------------
  r |- \x.m:t->u | s = (r, t)
  *)
  | Lam (x, m) ->
      let (s, env, u) = infer m in
      let t = try Env.find x env with
        | Not_found -> Types.newvar () in
      let r = Types.newvar () in
      Types.unify s (Types.Fun (r, t));
      (r, Env.remove x env, Types.Fun (t, u))

  (*
  s |- m:t     s |- n:u
  ---------------------
  s |- m n:v | t = u->v
  *)
  | App (m, n) ->
      let (r, em, t) = infer m in
      let (s, en, u) = infer n in
      Types.unify r s;
      let env = Env.union (fun x t u -> Types.unify t u; Some t) em en in
      let v = Types.newvar () in
      Types.unify t (Types.Fun (u, v));
      (r, env, v)

  (*
  s |- m:v        s, x:t |- n:u
  -----------------------------
  s |- let x = m in n:u | t = v
  *)
  | Let (x, m, n) ->
      let (r, em, v) = infer m in
      let (s, en, u) = infer n in
      let t = Env.find x en in
      let en = Env.remove x en in
      Types.unify r s;
      let env = Env.union (fun x t u -> Types.unify t u; Some t) em en in
      Types.unify t v;
      (r, env, u)