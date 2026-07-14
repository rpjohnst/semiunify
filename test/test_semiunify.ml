open Semiunify

(* adapted from https://okmij.org/ftp/ML/generalization/sound_eager.ml *)

[@@@warning "-8"]

let var x = Terms.Var x
let lam x m = Terms.Lam (x, m)
let app m n = Terms.App (m, n)
let let_ x m n = Terms.Let (x, m, n)

(*
x:a |- x:b | a < b
*)
let () = match Terms.infer (var "x") with
  | (_, _, Var {contents = Unbound _}) -> ()

(*
x:a |- x:b | a < b
------------------
  |- \x.x:a->[a]
*)
let () = match Terms.infer (lam "x" (var "x")) with
  | (_, _, Fun (
      Var {contents = Unbound _} as a,
      Var {contents = Link b}
    )) when a == b -> ()

let xyxy = lam "x" (lam "y" (app (var "x") (var "y")))

(*
x:a |- x:b | a < b   y:c |- y:d | c < d
---------------------------------------
 x:a, y:c |- x y:e | a < [d->e], c < d
 -------------------------------------
   x:a |- \y.x y:c->e | a < [[c]->e]
   ---------------------------------
      |- \x.\y.x y:[[c]->e]->c->e
*)
let () = match Terms.infer xyxy with
  | (_, _, Fun (
      Var {contents = Link (Fun (
        Var {contents = Link d},
        f
      ))},
      Fun (
        (Var {contents = Unbound _} as c),
        (Var {contents = Unbound _} as e)
      )
    )) when c == d && e == f -> ()

(*
            ...
---------------------------
|- \x.\y.x y:[[c]->e]->c->e   f:f |- f:g | f < g
------------------------------------------------
  |- let f = \x.\y.x y in f:[([j]->[k])->j->k]
*)
let () = match Terms.infer (let_ "f" xyxy (var "f")) with
  | (_, _, Var {contents = Link Fun (
      Fun (
        (Var {contents = Link h}),
        (Var {contents = Link i})
      ),
      Fun (
        (Var {contents = Unbound _} as j),
        (Var {contents = Unbound _} as k)
      )
    )}) when j == h && k == i -> ()

(*
z:a |- z:b | a < b   y:c |- y:d | c < d   x:e |- x:f | e < f
------------------   ---------------------------------------
   \z.z:a->[a]        y:c, x:e |- y x:g | c < [f->g], e < f
   --------------------------------------------------------
             x:e |- let y = \z.z in y x:g | e < g
             ------------------------------------
               |- \x.let y = \z.z in y x:e->[e]
*)
let () = match Terms.infer (lam "x" (let_ "y" (lam "z" (var "z"))
  (app (var "y") (var "x"))
)) with
  | (_, _, Fun (
      (Var {contents = Unbound _} as g),
      Var {contents = Link h}
  )) when g == h -> ()

(* \x.x x *)
let () = match Terms.infer (lam "x" (app (var "x") (var "x"))) with
  | _ -> assert false
  | exception Failure _ -> ()

(* \y.y \z.y z *)
let () = match Terms.infer (lam "y" (app
  (var "y")
  (lam "z" (app (var "y") (var "z")))
)) with
  | _ -> assert false
  | exception Failure _ -> ()

(*
x:a |- x:b | a < b   id:c |- id:d | c < d   id:e |- id:f | e < f
------------------   -------------------------------------------
  |- \x.x:a->[a]        id:[e] |- id id:g | e < [f->g], e < f
  -----------------------------------------------------------
              |- let id = \x.x in id id:[[i]->i]
*)
let () = match Terms.infer (let_ "id" (lam "x" (var "x"))
  (app (var "id") (var "id"))
) with
  | (_, _, Var {contents = Link Fun (
      Var {contents = Link h},
      (Var {contents = Unbound _} as i)
  )}) when h == i -> ()

(*
        x:a |- x:b | a < b
     ------------------------
     x:a |- \z.x:c->b | a < b   y:d |- y:e | d < e
--------------------------------------------------------
x:a |- let y = \z.x in y:[f->g] | a < b, [c->b] < [f->g]
--------------------------------------------------------
          |- \x.let y = \z.x in y:a->[f->[a]]
*)
let () = match Terms.infer (lam "x" (let_ "y" (lam "z" (var "x")) (var "y"))) with
  | (_, _, Fun (
      (Var {contents = Unbound _} as a),
      Var {contents = Link Fun (
        Var {contents = Unbound _},
        Var {contents = Link g}
      )}
  )) when a == g -> ()

(* \x.let y = x in y y
*)
let () = match Terms.infer (lam "x" (let_ "y" (var "x")
  (app (var "y") (var "y"))
)) with
  | _ -> assert false
  | exception Failure _ -> ()