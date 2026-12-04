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

From Stdlib Require Import Lia.
From Stdlib Require Import Reals.
Require Import Utilities.Words.


Abbreviation Vec := Wrd.

Open Scope nat_scope.

Lemma lt_lt_succ : forall {l m n}, l < m -> m < (S n) -> l < n.
Proof. lia. Qed.

Lemma lt_lt_succ_pred : forall {l m n}, l < m -> m < S n -> pred m < n.
Proof. lia. Qed.

Definition Missing (n : nat) (j : Ordinal n) (T : Type) :=
  { k : nat | k < n /\ k <> j } -> T.


Definition inject {T : Type} {n : nat} {j : Ordinal n} (w : Missing n j T) (x : T) : Wrd n T := 
  fun (k : Ordinal n) => match Nat.eq_dec k j with 
  | left _ => x
  | right Hjnek => w (exist _ _ (conj k.(val_lt _) Hjnek))
  end.

Close Scope nat_scope.

Definition is_scalar_antiderivative (If f : R -> R) := 
  forall x, derivable_pt_lim If x (f x).

(* If(...,tj,...) = int_0^tj f(t0,...,s,...) ds *)
Definition is_antiderivative {n : nat} (If f : Vec n R -> R) (j : Ordinal n) :=
  forall (x : Missing n j R), is_scalar_antiderivative (fun t => If (inject x t)) (fun t => f (inject x t)).



Open Scope R_scope.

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


Axiom fantiderivative : (R -> R) -> (R -> R).

Definition cts_antiderivative (f : R -> R) (fcts : continuity f) : (R -> R).
Proof. Admitted.

Instance RealFunction_Algebra : Algebra R (R -> R) :=
  (Algebras.Build_Algebra R (R->R) 
    (fun (c : R) (_ : R) => c) 
    (fun f1 f2 x => f1 x + f2 x)%R
    (fun f1 f2 x => f1 x * f2 x)%R ).

Definition PicardR (f : Univariate.Polynomial R) (x0 : R) (xi : R -> R) := 
  let fa := RealFunction_Algebra in
    Algebras.add (fa.(Algebras.cnst) x0) (fantiderivative (apply f xi)). 

Fixpoint PicardIterationR (f : Univariate.Polynomial R) (x0 : R) (n : nat) (xi0 : R -> R) :=
  match n with 
  | O => xi0
  | S m => PicardR f x0 (PicardIterationR f x0 m xi0)
  end.


Structure ValidatedFunctionAlgebra {VR VF : Type} := {
  F := (R -> R);
  cnst_ofR : R -> VR;
  Rmodels : VR -> R-> Prop;
  models : VF -> F-> Prop;
  refines : VF -> VF -> Prop := fun vf1 vf2 => forall f, models vf1 f -> models vf2 f; 
  eval : VF -> VR -> VR;
  cnst : VR -> VF;
  add : VF -> VF -> VF;
  mul : VF -> VF -> VF;
  antiderivative : VF -> VF;

  cnst_correct : forall (vc : VR) (c : R), 
    Rmodels vc c -> models (cnst vc) (fun x => c);
  add_correct : forall (vf1 vf2 : VF) (f1 f2 : F), 
    models vf1 f1 -> models vf2 f2 -> models (add vf1 vf2) (fun x => f1 x + f2 x);
  mul_correct : forall (vf1 vf2 : VF) (f1 f2 : F), 
    models vf1 f1 -> models vf2 f2 -> models (mul vf1 vf2) (fun x => f1 x * f2 x);
  antiderivative_correct : forall (vf : VF) (f If : F), 
    is_scalar_antiderivative If f ->  models vf f -> models (antiderivative vf) If
}.
Arguments ValidatedFunctionAlgebra (VR VF) : clear implicits.

Structure EffectiveFunctionAlgebra {VR VF : forall n : nat, Type} := {
  vfa : forall {n}, ValidatedFunctionAlgebra (VR n) (VF n);

  arbitrarily_accurate_models (fs : forall n, VF n) (f : R -> R) := 
    forall n, (vfa).(models) (fs n) f /\  (forall f', (forall n, (vfa).(models) (fs n) f') -> f = f');

  add_complete : forall f1 f2 : R -> R, forall fs1 fs2 : (forall n, VF n), 
    arbitrarily_accurate_models fs1 f1 -> arbitrarily_accurate_models fs2 f2 ->
      arbitrarily_accurate_models (fun n => vfa.(add) (fs1 n) (fs2 n)) (fun x => f1 x + f2 x)
}.


Instance IntFunction_Algebra : Algebra Z (Z -> Z) :=
  (Algebras.Build_Algebra Z (Z->Z) 
    (fun (c : Z) (_ : Z) => c) 
    (fun f1 f2 x => f1 x + f2 x)%Z
    (fun f1 f2 x => f1 x * f2 x)%Z ).


Definition fapply (p : Polynomial R) (f : R -> R) :=
  @apply R (R->R) RealFunction_Algebra p f.

Definition vfapply {VR VF} (vfa : ValidatedFunctionAlgebra VR VF) (p : Polynomial R) (vf : VF) :=
  let alg := Algebras.Build_Algebra R VF 
    (fun r => vfa.(cnst) (vfa.(cnst_ofR) r)) (vfa.(add)) (vfa.(mul)) in 
  @apply R VF alg p vf.

Theorem apply_correct {VR VF : Type} (vfa : ValidatedFunctionAlgebra VR VF) :
  forall (p : Polynomial R) (vf : VF) (f : R->R), 
    vfa.(models) vf f -> vfa.(models) (vfapply vfa p vf) (fapply p f).
Proof.
Admitted.



Instance ValidatedFunction_Algebra {VR VF} ( vfa : @ValidatedFunctionAlgebra VR VF) : Algebra VR VF := 
{
  cnst := cnst vfa;
  add := add vfa;
  mul := mul vfa;
}.


End Univariate.



Section Picard.
 
Context `{VR : Type} `{VF : Type} `{VRA : Algebra R VR} `{VFA : @Univariate.ValidatedFunctionAlgebra VR VF}.

Abbreviation cnst := (@Univariate.cnst VR VF VFA).
Abbreviation add := (@Univariate.add VR VF VFA).
Abbreviation apply := (@Univariate.vfapply VR VF VFA).
Abbreviation antiderivative := (@Univariate.antiderivative VR VF VFA).

Definition RtoVR : R -> VR := @Algebras.cnst R VR VRA.

Definition Picard (f : Univariate.Polynomial R) (x0 : R) (xi : VF) := 
  add (cnst (RtoVR x0)) (antiderivative (apply f xi)). 

Fixpoint PicardIteration (f : Univariate.Polynomial R) (x0 : R) (n : nat) (xi0 : VF) :=
  match n with 
  | O => xi0
  | S m => Picard f x0 (PicardIteration f x0 m xi0)
  end.

End Picard.

Close Scope R_scope.
