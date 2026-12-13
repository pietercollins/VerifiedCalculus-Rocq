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

From Stdlib Require Import Reals.

Definition Rexp : R -> R := exp.
Definition Rlog : R -> R := ln.
Definition Rsin : R -> R := sin.
Definition Rcos : R -> R := cos.
Definition Ratan : R -> R := atan.



Module A.

Class Algebra {X A : Type} := {
  cnst : X -> A;
  add : A -> A -> A;
  mul : A -> A -> A;
}.
Arguments Algebra (X A) : clear implicits.

Instance Inject_Algebra {X VX A} ( inj : X -> VX ) (alg : Algebra VX A) : Algebra X A := 
{
  cnst := fun (x : X) => @cnst VX A alg (inj x);
  add := @add VX A alg;
  mul := @mul VX A alg;
}.

Class ElementaryAlgebra {C A : Type} {AlgA : Algebra C A} : Type := {
  neg : A -> A;
  exp : A -> A;
  log : A -> A;
  sin : A -> A;
  cos : A -> A;
  atan : A -> A;
}.
Arguments ElementaryAlgebra (C A) {AlgA}.

End A.

Abbreviation Algebra := A.Algebra.
Abbreviation Build_Algebra := A.Build_Algebra.
Abbreviation ElementaryAlgebra := A.ElementaryAlgebra.
Abbreviation Build_ElementaryAlgebra := A.Build_ElementaryAlgebra.

#[export] Instance Real_Algebra : Algebra R R := {
  cnst := fun c => c;
  add := Rplus;
  mul := Rmult;
}.

Instance Real_ElementaryAlgebra : ElementaryAlgebra R R := {
  neg := Ropp;
  exp := Rexp;
  log := Rlog;
  sin := Rsin;
  cos := Rcos;
  atan := Ratan;
}.

(* Arguments ElementaryAlgebra (C A) {AlgA}. *)

Inductive ElementaryFunction {C V : Type} : Type := 
  | Cnst : C -> @ElementaryFunction C V 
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

Fixpoint eval {C A V : Type} `{AlgA : Algebra C A} {ElAlgA : ElementaryAlgebra C A}
   (f : @ElementaryFunction C V) (a : V -> A) : A :=
  match f with
  | Cnst c => A.cnst c 
  | Var v => a v
  | Neg f' => A.neg (eval f' a)
  | Add f1' f2' => A.add (eval f1' a) (eval f2' a)
  | Mul f1' f2' => A.mul (eval f1' a) (eval f2' a)
  | Exp f' => A.exp (eval f' a)
  | Log f' => A.log (eval f' a)
  | Sin f' => A.sin (eval f' a)
  | Cos f' => A.cos (eval f' a)
  | Atan f' => A.atan (eval f' a)
  end.

Instance RealFunction_Algebra : forall X, Algebra R (X->R) :=
{
  cnst := fun c => fun _ => c;
  add := fun f1 f2 x => Rplus (f1 x) (f2 x);
  mul := fun f1 f2 x => Rmult (f1 x) (f2 x);
}.

Instance RealFunction_ElementaryAlgebra : forall X, ElementaryAlgebra R (X->R) :=
{
  neg := fun f x => Ropp (f x);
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
