(******************************************************************************
 *  Algebra/Algebras.v
 *
 *  Copyright 2026 Pieter Collins
 *
 ******************************************************************************)

(*
 * This file is part of the Verified Calculus Library.
 *
 * The Verified Calculus Library is free software: you can redistribute it
 * and/or modify it under the terms of the GNU General Public License as
 * published by the Free Software Foundation, either version 3 of the License,
 * or (at your option) any later version.
 *
 * The Verified Calculus Library is distributed in the hope that it will be
 * useful, but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU General
 * Public License for more details.
 *
 * You should have received a copy of the GNU General Public License along with
 * the Verified Calculus Library. If not, see <https://www.gnu.org/licenses/>.
 *)


From Stdlib Require Export Reals.


Module Algebras.

Class ElementaryAlgebra {A C : Type} := {
  const : C -> A;
  neg : A -> A;
  add : A -> A -> A;
  mul : A -> A -> A;
  exp : A -> A;
  log : A -> A;
  sin : A -> A;
  cos : A -> A;
  atan : A -> A;
}.

Arguments ElementaryAlgebra (A C) : clear implicits.

Inductive ElementaryFunction {C V : Type} : Type := 
  | Const : C -> @ElementaryFunction C V 
  | Var : V -> @ElementaryFunction C V
  | Neg : @ElementaryFunction C V -> @ElementaryFunction C V
  | Add : @ElementaryFunction C V -> @ElementaryFunction C V -> @ElementaryFunction C V
  | Mul : @ElementaryFunction C V -> @ElementaryFunction C V -> @ElementaryFunction C V
  | Exp : @ElementaryFunction C V -> @ElementaryFunction C V
  | Log : @ElementaryFunction C V -> @ElementaryFunction C V
  | Sin : @ElementaryFunction C V -> @ElementaryFunction C V
  | Cos : @ElementaryFunction C V -> @ElementaryFunction C V
  | Atan : @ElementaryFunction C V -> @ElementaryFunction C V
.

Arguments ElementaryFunction (C V) : clear implicits.

Fixpoint eval {A C V : Type} {EA : @ElementaryAlgebra A C} (f : @ElementaryFunction C V) (a : V -> A) : A :=
  match f with
  | Const c => const c 
  | Var v => a v
  | Neg f' => neg (eval f' a)
  | Add f1' f2' => add (eval f1' a) (eval f2' a)
  | Mul f1' f2' => mul (eval f1' a) (eval f2' a)
  | Exp f' => exp (eval f' a)
  | Log f' => log (eval f' a)
  | Sin f' => sin (eval f' a)
  | Cos f' => cos (eval f' a)
  | Atan f' => atan (eval f' a)
  end.

End Algebras.

Instance Real_ElementaryAlgebra : Algebras.ElementaryAlgebra R R :=
{
  const := fun c => c;
  neg := Ropp;
  add := Rplus;
  mul := Rmult;
  exp := exp;
  log := ln;
  sin := sin;
  cos := cos;
  atan := atan;
}.

Instance RealFunction_ElementaryAlgebra : forall X, Algebras.ElementaryAlgebra (X->R) R :=
{
  const := fun c => fun _ => c;
  neg := fun f x => Ropp (f x);
  add := fun f1 f2 x => Rplus (f1 x) (f2 x);
  mul := fun f1 f2 x => Rmult (f1 x) (f2 x);
  exp := fun f x => exp (f x);
  log := fun f x => ln (f x);
  sin := fun f x => sin (f x);
  cos := fun f x => cos (f x);
  atan := fun f x => atan (f x);
}.



Module Information.

Class Validated (X Y : Type) {
  models : X -> Y -> Prop
}.

Fail Class CorrectValidatedRealFunction {VF VX VR X : Type}
  (ModelF : Validated VF (X -> R)) (ModelX : Validated VX X) (ModelR : Validated VR R) := 
{
  eval : VF -> VX -> VR
}.

Fail Class CorrectValidatedElementaryAlgebra {A B X Y} (ModelA : Validated A B) (ModelX : Validated X Y) := {
  const_correct : forall (x : X) (y : Y), models x y -> models (const x) (const y)
  neg_correct : forall (a : A) (b : B), models a b -> models (neg a) (neg b)
}.

End Information.
