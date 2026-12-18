(******************************************************************************
 *  Functions/PolynomialModel.v
 *
 *  Copyright 2010 ilad Niqui
 *            2023-26 ieter Collins
 *
 ******************************************************************************)

(*
 * This file is part of the Verified Calculus Library.
 *
 * The Verified Calculus Library is free software: you can redistribute it
 * and/or modify it under the terms of the GNU General ublic License as
 * published by the Free Software Foundation, either version 3 of the License,
 * or (at your option) any later version.
 *
 * The Verified Calculus Library is distributed in the hope that it will be
 * useful, but WITHOUT ANY WARRANTY; without even the implied warranty of
 * ERCHANTABILITY or FITNESS FOR A ARTICULAR URPOSE. See the GNU General
 * ublic License for more details.
 *
 * You should have received a copy of the GNU General ublic License along with
 * the Verified Calculus Library. If not, see <https://www.gnu.org/licenses/>.
 *)


From Stdlib Require Import Ensembles.
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import NArith.

From Stdlib Require Import Reals.
From Stdlib Require Import Reals.Rbase.
From Stdlib Require Import Reals.Rfunctions.
From Stdlib Require Import Reals.Rbasic_fun.
From Stdlib Require Import Reals.Rbasic_fun.
From Stdlib Require Import Reals.Rdefinitions.

From Stdlib Require Import List.

From Stdlib Require Import Recdef.
From Stdlib Require Import Lia.

Require Import Utilities.Words.
Require Import RealAddenda.
Require Import Floats.

Require Import Bounds.

Require Export PolynomialBases.


Definition Polynomial {I F : Type} {BsI : Basis I} {FltF : Float F} := list (I*F).
Arguments Polynomial {I F} (BsI FltF).

Module P.

Section Polynomial_section.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.

Abbreviation X := BsI.(I.X).
Abbreviation phi := BsI.(I.phi).
Abbreviation D := BsI.(I.D).


Fixpoint ax_eval (p : Polynomial BsI FltF) (x : X) : R :=
  match p with
  | nil => 0
  | t0 :: p1 =>  (F.injR (snd t0) * (I.phi (fst t0) x)) + ax_eval p1 x
  end.

Definition models 
    (D : Ensemble X) (p : Polynomial BsI FltF) (f : X -> R) (e : R) := 
  forall x, x ∈ D -> (Rabs (ax_eval p x - f x) <= e)%R .

Lemma ax_eval_nil : forall x,
  ax_eval nil x = 0.
Proof. trivial. Qed.

Lemma ax_eval_cons: forall t0 p1 x,
  ax_eval (t0 :: p1) x = (F.injR (snd t0)) * (phi (fst t0) x) + ax_eval p1 x.
Proof. trivial. Qed.


Definition tail (p : Polynomial BsI FltF) : Polynomial BsI FltF :=
  tail p.


(* Polynomial norm : || p || = \sum_u |a_i| *)
Function norm (p : Polynomial BsI FltF) : F :=
  match p with
  | nil  => F.null
  | t0 :: p1 => F.add_up (F.abs_exact (snd t0)) (norm p1)
  end.

Lemma norm_nil : norm nil = F.null.
Proof. trivial. Qed.

Lemma norm_cons : forall t0 p1,
  norm (t0 :: p1) = F.add_up (F.abs_exact (snd t0)) (norm p1).
Proof. trivial. Qed.

Lemma norm_cons_pair : forall i0 c0 p1,
  norm ((i0,c0) :: p1) = F.add_up (F.abs_exact c0) (norm p1).
Proof. trivial. Qed.

Lemma norm_correct {D : Ensemble X} (unit_dom : forall (i : I) (x : X), (x ∈ D) -> (Rabs (phi i x) <= 1)%R) :
 forall p x, x ∈ D -> (Rabs (ax_eval p x) <= F.injR (norm p))%R.
Proof.
  intros p.
  intros x Hx.
  induction p as [|(i0,c0) p].
  - rewrite -> ax_eval_nil, norm_nil.
    unfold F.null; rewrite F.ninjr_spec; rewrite Rabs_R0; auto with real.
  - rewrite -> ax_eval_cons.
    rewrite -> norm_cons.
    apply Rle_trans with ( (F.injR (F.abs_exact c0)) + F.injR (norm p) ); [| apply Rge_le; apply F.add_up_spec].
    apply Rle_trans with ( (Rabs (F.injR c0 * (phi i0 x))) + (Rabs (ax_eval p x))); [apply Rabs_triang|].
    apply Rplus_le_compat; [|apply IHp].
    rewrite F.abs_exact_spec.
    rewrite Rabs_mult.
    stepr (Rabs (F.injR c0)*1) by ring.
    apply Rmult_le_compat_l; [apply Rabs_pos|].
    exact (unit_dom i0 x Hx).
Qed.

Definition difference (p : Polynomial BsI FltF) (f : X -> R) :=
  fun x => f x - ax_eval p x.

End Polynomial_section.
End P.



Record PolynomialModel {I F : Type} {BsI : Basis I} {FltF : Float F} :=
  { polynomial : Polynomial BsI FltF; error: F; }.
Arguments PolynomialModel {I F} (BsI FltF).
Arguments Build_PolynomialModel {I F} (BsI FltF).


Module PM.

Open Scope R_scope.

Section PolynomialModel_section.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.

Abbreviation X := BsI.(I.X).
Abbreviation phi := BsI.(I.phi).

Definition models 
    (D : Ensemble X) (t : PolynomialModel BsI FltF) (f : X -> R) := 
  forall x, x ∈ D -> (Rabs ((P.ax_eval t.(polynomial) x) - f(x)) <= F.injR (t.(error)))%R .

Abbreviation D := BsI.(I.D).

Lemma models_extensional : forall t f1 f2, models D t f1 -> (forall x, x ∈ D -> f1 x = f2 x) -> models D t f2.
Proof.
 intros t f1 f2 H H_ext x Hx.
 specialize (H _ Hx).
 stepl (Rabs (P.ax_eval t.(polynomial) x - f1 x)); trivial.
 f_equal. rewrite H_ext. reflexivity. exact Hx.
Qed.


Function norm (t : PolynomialModel BsI FltF) : F :=
  F.add up (P.norm t.(polynomial)) t.(error).


Lemma error_nonneg : forall t f, models D t f -> 0<=F.injR t.(error).
Proof.
 intros t f Ht.
 destruct I.unit_dom_inhabited as [x Hx].
 apply Rle_trans with (Rabs (P.ax_eval t.(polynomial) x - f x));[ apply Rabs_pos| apply Ht; auto with real].
Qed.

Definition zero : PolynomialModel BsI FltF :=
  {| polynomial :=nil;  error:=F.null |}.

Definition constant c : PolynomialModel BsI FltF :=
  {| polynomial := (I.zero, c) :: nil; error := F.null |}.

Theorem constant_correct : forall a,
  models D (constant a) (fun _ => F.injR a).
Proof.
  intros a.
  unfold models, constant.
  simpl.
  intros x Hx.
  replace (F.injR F.null) with (0%R) by (unfold F.null; rewrite -> F.ninjr_spec; reflexivity).
  rewrite -> I.phi_zero. rewrite -> Rplus_0_r.
  unfold Rminus. rewrite -> Rmult_1_r. rewrite -> Rplus_opp_r. rewrite -> Rabs_R0. apply Req_le. exact eq_refl.
Qed.

Definition error_ball e : PolynomialModel BsI FltF :=
  {| polynomial := nil; error := e |}.


Theorem norm_correct : forall t f,
  models D t f -> forall x, x ∈ D -> Rabs (f x) <= F.injR (norm t).
Proof.
  intros t f H x Hx.
  destruct t as [p e].
  unfold models in H.
  unfold norm.
  simpl in *.
  apply Rle_trans with (F.injR (P.norm p) + F.injR e).
  apply Rle_trans with (Rabs (P.ax_eval p x) + F.injR e).
  - specialize (H x Hx).
    set (px := P.ax_eval p x).
    replace (f x) with (px + (f x - px)).
    apply Rle_trans with (Rabs px + Rabs (f x - px)).
    apply Rabs_triang.
    apply Rplus_le_compat_l.
    rewrite -> Rabs_minus_sym.
    exact H.
    field.
  - apply Rplus_le_compat_r.
    apply (P.norm_correct I.unit_dom). exact Hx.
  - apply F.add_up_le_spec.
Qed.


Definition tail (t : PolynomialModel BsI FltF) : PolynomialModel BsI FltF := 
  match t with
  | {| polynomial := nil; error :=e |} => 
        Build_PolynomialModel BsI FltF nil F.null
  | {| polynomial := t0 :: p1; error :=e |} =>
        Build_PolynomialModel BsI FltF p1 e
  end.

Theorem tail_correct:forall t f, models D t f -> forall i0 c0 p,
  t.(polynomial) = (i0,c0) :: p -> models D (tail t) (fun x=>f(x)- (F.injR c0)*(phi i0 x)).
Proof.
  intros [[|(i0,c0) p] e] f H_t i c l hyp.
  discriminate hyp.

  unfold models in *; simpl in *.
  intros x Hx.
  specialize (H_t _ Hx); inversion hyp; subst i0; subst c0; subst p;
  stepl (Rabs (F.injR c * (phi i x) + P.ax_eval l x - f x)); trivial; f_equal. ring.
Qed.


Close Scope R_scope.

End PolynomialModel_section.

End PM.
