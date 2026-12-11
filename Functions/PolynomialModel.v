(******************************************************************************
 *  Functions/PolynomialModel.v
 *
 *  Copyright 2010 Milad Niqui
 *            2023-26 Pieter Collins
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


From Stdlib Require Import Ensembles.
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import NArith.

From Stdlib Require Export Reals.
From Stdlib Require Export Reals.Rbase.
From Stdlib Require Export Reals.Rfunctions.
From Stdlib Require Export Reals.Rbasic_fun.
From Stdlib Require Export Reals.Rbasic_fun.
From Stdlib Require Export Reals.Rdefinitions.

From Stdlib Require Export List.

From Stdlib Require Import Recdef.
From Stdlib Require Import Lia.

Require Import Utilities.Words.
Require Export RealAddenda.
Require Export Floats.

Require Export Bounds.

Require Export PolynomialBases.


Definition Polynomial {I F : Type} {BsI : Basis I} {FltF : Float F} := list (I*F).
Arguments Polynomial {I F} (BsI FltF).

Record PolynomialModel {I F : Type} {BsI : Basis I} {FltF : Float F} :=
  { polynomial : Polynomial BsI FltF; error: F; }.
Arguments PolynomialModel {I F} (BsI FltF).

Arguments Build_PolynomialModel {I F} (BsI FltF).


Section Polynomial_Models.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Fixpoint Pax_eval (p : Polynomial BsI FltF) (x : X) : R :=
  match p with
  | nil => 0
  | t0 :: p1 =>  (F.injR (snd t0) * (I.phi (fst t0) x)) + Pax_eval p1 x
  end.

Definition PMmodels 
    (D : Ensemble X) (t : PolynomialModel BsI FltF) (f : X -> R) := 
  forall x, x ∈ D -> (Rabs ((Pax_eval t.(polynomial) x) - f(x)) <= F.injR (t.(error)))%R .

Definition Ptail (p : Polynomial BsI FltF) : Polynomial BsI FltF :=
  tail p.

Lemma Pax_eval_nil : forall x,
  @Pax_eval nil x = 0.
Proof. trivial. Qed.

Lemma Pax_eval_cons: forall t0 p1 x,
  Pax_eval (t0 :: p1) x = (F.injR (snd t0)) * (phi (fst t0) x) + Pax_eval p1 x.
Proof. trivial. Qed.

(* Polynomial norm : || p || = \sum_u |a_i| *)
Function Pnorm (p : Polynomial BsI FltF) : F :=
  match p with
  | nil  => F.null
  | t0 :: p1 => F.add_up (F.abs_exact (snd t0)) (Pnorm p1)
  end.

Lemma Pnorm_nil : Pnorm nil = F.null.
Proof. trivial. Qed.

Lemma Pnorm_cons : forall t0 p1,
  Pnorm (t0 :: p1) = F.add_up (F.abs_exact (snd t0)) (Pnorm p1).
Proof. trivial. Qed.

Lemma Pnorm_cons_pair : forall i0 c0 p1,
  Pnorm ((i0,c0) :: p1) = F.add_up (F.abs_exact c0) (Pnorm p1).
Proof. trivial. Qed.

Lemma Pnorm_correct {D : Ensemble X} (unit_dom : forall (i : I) (x : X), (x ∈ D) -> (Rabs (phi i x) <= 1)%R) :
 forall p x, x ∈ D -> (Rabs (Pax_eval p x) <= F.injR (Pnorm p))%R.
Proof.
  intros p.
  intros x Hx.
  induction p as [|(i0,c0) p].
  - rewrite -> Pax_eval_nil, Pnorm_nil.
    unfold F.null; rewrite F.ninjr_spec; rewrite Rabs_R0; auto with real.
  - rewrite -> Pax_eval_cons.
    rewrite -> Pnorm_cons.
    apply Rle_trans with ( (F.injR (F.abs_exact c0)) + F.injR (Pnorm p) ); [| apply Rge_le; apply F.add_up_spec].
    apply Rle_trans with ( (Rabs (F.injR c0 * (phi i0 x))) + (Rabs (Pax_eval p x))); [apply Rabs_triang|].
    apply Rplus_le_compat; [|apply IHp].
    rewrite F.abs_exact_spec.
    rewrite Rabs_mult.
    stepr (Rabs (F.injR c0)*1) by ring.
    apply Rmult_le_compat_l; [apply Rabs_pos|].
    exact (unit_dom i0 x Hx).
Qed.


Open Scope R_scope.

Function PMnorm (t : PolynomialModel BsI FltF) : F :=
  F.add up (Pnorm t.(polynomial)) t.(error).

(* `multiplying' by polynomial norm *)
Definition Pscale_norm e sp := F.mul_up e (Pnorm sp).

Definition Pdifference (p : Polynomial BsI FltF) (f:X->R) (x:X) :=
  f(x)-(Pax_eval p x).

Lemma PMmodels_extensional : forall t f1 f2, PMmodels D t f1 -> (forall x, x ∈ D -> f1 x = f2 x) -> PMmodels D t f2.
Proof.
 intros t f1 f2 H H_ext x Hx.
 specialize (H _ Hx).
 stepl (Rabs (Pax_eval t.(polynomial) x - f1 x)); trivial.
 f_equal. rewrite H_ext. reflexivity. exact Hx.
Qed.


Lemma PMerror_nonneg : forall t f, PMmodels D t f -> 0<=F.injR t.(error).
Proof.
 intros t f Ht.
 destruct I.unit_dom_inhabited as [x Hx].
 apply Rle_trans with (Rabs (Pax_eval t.(polynomial) x - f x));[ apply Rabs_pos| apply Ht; auto with real].
Qed.

Definition PMzero : PolynomialModel BsI FltF :=
  {| polynomial :=nil;  error:=F.null |}.

Definition PMconstant c : PolynomialModel BsI FltF :=
  {| polynomial := (I.zero, c) :: nil; error := F.null |}.

Definition PMerror_ball e : PolynomialModel BsI FltF :=
  {| polynomial := nil; error := e |}.

Lemma PMconstant_correct : forall a,
  PMmodels D (PMconstant a) (fun _ => F.injR a).
Proof.
  intros a.
  unfold PMmodels, PMconstant.
  simpl.
  intros x Hx.
  replace (F.injR F.null) with (0%R) by (unfold F.null; rewrite -> F.ninjr_spec; reflexivity).
  rewrite -> I.phi_zero. rewrite -> Rplus_0_r.
  unfold Rminus. rewrite -> Rmult_1_r. rewrite -> Rplus_opp_r. rewrite -> Rabs_R0. apply Req_le. exact eq_refl.
Qed.


Lemma PMnorm_correct : forall t f,
  PMmodels D t f -> forall x, x ∈ D -> Rabs (f x) <= F.injR (PMnorm t).
Proof.
  intros t f H x Hx.
  destruct t as [p e].
  unfold PMmodels in H.
  unfold PMnorm.
  simpl in *.
  apply Rle_trans with (F.injR (Pnorm p) + F.injR e).
  apply Rle_trans with (Rabs (Pax_eval p x) + F.injR e).
  - specialize (H x Hx).
    set (px := Pax_eval p x).
    replace (f x) with (px + (f x - px)).
    apply Rle_trans with (Rabs px + Rabs (f x - px)).
    apply Rabs_triang.
    apply Rplus_le_compat_l.
    rewrite -> Rabs_minus_sym.
    exact H.
    field.
  - apply Rplus_le_compat_r.
    apply (Pnorm_correct I.unit_dom). exact Hx.
  - apply F.add_up_le_spec.
Qed.


Definition PMtail (t : PolynomialModel BsI FltF) : PolynomialModel BsI FltF := 
  match t with
  | {| polynomial := nil; error :=e |} => 
        Build_PolynomialModel BsI FltF nil F.null
  | {| polynomial := t0 :: p1; error :=e |} =>
        Build_PolynomialModel BsI FltF p1 e
  end.


Theorem PMtail_correct:forall t f, PMmodels D t f -> forall i0 c0 p,
  t.(polynomial) = (i0,c0) :: p -> PMmodels D (PMtail t) (fun x=>f(x)- (F.injR c0)*(phi i0 x)).
Proof.
  intros [[|(i0,c0) p] e] f H_t i c l hyp.
  discriminate hyp.

  unfold PMmodels in *; simpl in *.
  intros x Hx.
  specialize (H_t _ Hx); inversion hyp; subst i0; subst c0; subst p;
  stepl (Rabs (F.injR c * (phi i x) + Pax_eval l x - f x)); trivial; f_equal. ring.
Qed.


Close Scope R_scope.

End Polynomial_Models.
