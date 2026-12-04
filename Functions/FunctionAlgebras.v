(******************************************************************************
 *  Functions/FunctionAlgebras.v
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
Require Import Utilities.Words.

Abbreviation Vec := Wrd.

Open Scope R_scope.

(* If(...,tj,...) = int_0^tj f(t0,...,s,...) ds *)

Axiom is_antiderivative : forall {N : nat} (If f : Vec N R -> R) (j : Ordinal N), Prop.
Axiom is_scalar_antiderivative : forall (If f : R -> R), Prop.


(*
Axiom is_antiderivative (N : nat) (If f : Vec N R -> R) (j : Ordinal N) : Prop.
*)

Module Multivariate.

Class ValidatedFunctionAlgebra {N : nat} {VF VR : Type} := {
  RN := Vec N R;
  VRN := Vec N VR;
  F := (RN -> R);
  models : VF -> F-> Prop;
  eval : VF -> VRN -> VR;
  cnst : VR -> R;
  add : VF -> VF -> VF;
  mul : VF -> VF -> VF;
  antiderivative : VF -> (Ordinal N) -> VF;

  add_correct : forall (vf1 vf2 : VF) (f1 f2 : F), 
    models vf1 f1 -> models vf2 f2 -> models (add vf1 vf2) (fun x => f1 x + f2 x);
  mul_correct : forall (vf1 vf2 : VF) (f1 f2 : F), 
    models vf1 f1 -> models vf2 f2 -> models (mul vf1 vf2) (fun x => f1 x * f2 x);
  antiderivative_correct : forall (vf : VF) (f If : F) (j : Ordinal N), 
    is_antiderivative If f j ->  models vf f -> models (antiderivative vf j) If
}.

End Multivariate.

Module Algebras.

Class Algebra {X A : Type} := {
  cnst : X -> A;
  add : A -> A -> A;
  mul : A -> A -> A;
}.
Arguments Algebra (X A) : clear implicits.


Instance Inject_Algebra {X VX A} ( inj : X -> VX ) (alg : @Algebra VX A) : @Algebra X A := 
{
  cnst := fun (x : X) => @cnst VX A alg (inj x);
  add := @add VX A alg;
  mul := @mul VX A alg;
}.

End Algebras.

Abbreviation Algebra := Algebras.Algebra.

Module Univariate.

Inductive Polynomial {C : Type} := 
  | Var : Polynomial 
  | Cnst : C -> Polynomial
  | Add : Polynomial -> Polynomial -> Polynomial
  | Mul : Polynomial -> Polynomial -> Polynomial
.
Arguments Polynomial (C) : clear implicits.


Fixpoint apply {X A : Type} {AlgA : Algebra X A} (p : Polynomial X) : A -> A :=
  fun a =>  
    match p with
    | Var => a
    | Cnst c => Algebras.cnst c
    | Add p1 p2 => Algebras.add (apply p1 a) (apply p2 a)
    | Mul p1 p2 => Algebras.mul (apply p1 a) (apply p2 a)
    end
.

Structure ValidatedFunctionAlgebra {VR VF : Type} := {
  F := (R -> R);
  models : VF -> F-> Prop;
  refines : VF -> VF -> Prop := fun vf1 vf2 => forall f, models vf1 f -> models vf2 f; 
  eval : VF -> VR -> VR;
  cnst : VR -> VF;
  add : VF -> VF -> VF;
  mul : VF -> VF -> VF;
  antiderivative : VF -> VF;

  add_correct : forall (vf1 vf2 : VF) (f1 f2 : F), 
    models vf1 f1 -> models vf2 f2 -> models (add vf1 vf2) (fun x => f1 x + f2 x);
  mul_correct : forall (vf1 vf2 : VF) (f1 f2 : F), 
    models vf1 f1 -> models vf2 f2 -> models (mul vf1 vf2) (fun x => f1 x * f2 x);
  antiderivative_correct : forall (vf : VF) (f If : F), 
    is_scalar_antiderivative If f ->  models vf f -> models (antiderivative vf) If
}.
Arguments ValidatedFunctionAlgebra (VR VF) : clear implicits.


Open Scope R_scope.

Instance IntFunction_Algebra : Algebra Z (Z -> Z) :=
  (Algebras.Build_Algebra Z (Z->Z) 
    (fun (c : Z) (_ : Z) => c) 
    (fun f1 f2 x => f1 x + f2 x)%Z
    (fun f1 f2 x => f1 x * f2 x)%Z ).

Instance RealFunction_Algebra : Algebra R (R -> R) :=
  (Algebras.Build_Algebra R (R->R) 
    (fun (c : R) (_ : R) => c) 
    (fun f1 f2 x => f1 x + f2 x)%R
    (fun f1 f2 x => f1 x * f2 x)%R ).


Instance ValidatedFunction_Algebra {VR VF} ( vfa : @ValidatedFunctionAlgebra VR VF) : Algebra VR VF := 
{
  cnst := cnst vfa;
  add := add vfa;
  mul := mul vfa;
}.

End Univariate.

Section Picard.

Context `{VR : Type} `{VF : Type} `{VFA : @Univariate.ValidatedFunctionAlgebra VR VF}.

Check VFA.
Check @Univariate.antiderivative VR VF VFA.
Check Univariate.add.

Abbreviation cnst := (@Univariate.cnst VR VF VFA).
Abbreviation add := (@Univariate.add VR VF VFA).
Abbreviation apply := (@Univariate.apply R VR VF (Univariate.ValidatedFunction_Algebra VFA) ).
Abbreviation antiderivative := (@Univariate.antiderivative VR VF VFA).

Axiom RtoVR : R -> VR.

Definition Picard (f : Univariate.Polynomial R) (x0 : R) (xi : VF) := 
  add (cnst (RtoVR x0)) (antiderivative (apply f xi)). 

Fixpoint PicardIteration(f : Univariate.Polynomial R) (x0 : R) (n : nat) (xi0 : VF) :=
  match n with 
  | 0 => xi0
  | S m => Picard f x0 (PicardIteration f x0 m xi0)
  end.

Close Scope R_scope.
