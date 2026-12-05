(******************************************************************************
 *  Functions/PolynomialModelsDivide.v
 *
 *  Copyright 2023 Pieter Collins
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


Require Import Sum.

Require Export PolynomialModels.
Require Export PolynomialModelAdd.
Require Export PolynomialModelSubtract.
Require Export PolynomialModelScale.
Require Export PolynomialModelMonomialScale.
Require Export PolynomialModelMultiply.

From Stdlib Require Import Ensembles.
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import Recdef.
From Stdlib Require Import Lia.
From Stdlib Require Import Lra.

Section Polynomial_Model_Divide.

Open Scope R_scope.

Context `{I : Type}.
Context `{ltbI : I -> I -> bool }.
Context `{OrderI : Order I (fun i1 i2 => ltbI i1 i2 = true)}.
Context `{lt_eq_lt_decI : let ltI := fun i1 i2 => ltbI i1 i2 = true in forall i1 i2 : I, {ltI i1 i2} + {eq i1 i2} + {ltI i2 i1}}.
Context `{addI : I -> I -> I}.
Context `{X : Type} `{phi : I -> X -> R}.
Context `{F : Type} `{FltF : Float F}.
Context `{D : Ensemble X}.

Definition ltI :=  fun i1 i2 => ltbI i1 i2 = true.
Axiom Iadd_lt_mono_l : forall (a1 b2 c2 :  I), ltI (addI a1 b2) (addI a1 c2) <-> ltI b2 c2.
Axiom Iunit_basis : forall (i :  I) (x : X), (x ∈ D) -> Rabs (phi i x) <= 1.
Axiom Ibasis_add : forall a1 a2 x, phi (addI a1 a2) x = (phi a1 x) * (phi a2 x).

Axiom unit_dom : forall (i : I) (x : X), (x ∈ D) -> (Rabs (phi i x) <= 1)%R. 
Axiom unit_dom_inhabited : exists x, x ∈ D.


Lemma PMmodels_approximation : forall t f f' d,
  PMmodels D t f -> (forall x, x ∈ D -> Rdist (f x) (f' x) <= F.injR d) ->
    PMmodels D (@PMadd I ltbI X phi F FltF t (PMerror_ball d)) f'.
Proof.
  unfold PMmodels.
  intros t f f' d.
  intros Hf He.
  destruct t as [p e].
  intros x Hx.
  specialize (Hf x Hx).
  specialize (He x Hx).
  simpl in *.
  unfold PMerror_ball, PMadd.
  simpl.
  unfold PMadd_error. simpl.
  rewrite -> (Padd_approx_eq_nil_r p).
  rewrite -> (Padd_error_eq_nil_r p).
  simpl.
  apply Rle_trans with (Rabs (Pax_eval p x - f x) + Rabs (f x - f' x)).
  - apply Rabs_dist_triang.
  - apply Rle_trans with (F.injR e + F.injR d).
    -- apply Rplus_le_compat. exact Hf. exact He.
    -- stepl ((F.injR e + F.injR d) + 0%R) by ring.
       rewrite <- F.null_spec.
       apply Rle_trans with (F.injR (F.add up e d) + F.injR F.null).
       --- apply Rplus_le_compat_r. apply F.add_up_le_spec.
       --- apply F.add_up_le_spec.
Qed.



Fixpoint PMgeometric n p :=
  match n with
  | O => PMconstant F.unit
  | S m => @PMadd I ltbI X phi F FltF (PMconstant F.unit) (@PMmul I ltbI addI X phi F FltF p (PMgeometric m p))
  end
.

Theorem PMgeometric_correct : forall n t f,
  PMmodels D t f -> PMmodels D (PMgeometric n t) (Fgeometric n f).
Proof.
  intros n t f H.
  induction n.
  - simpl.
    rewrite <- F.unit_spec. apply PMconstant_correct.
  - simpl.
    apply (@PMadd_correct I ltbI OrderI lt_eq_lt_decI).
    -- rewrite <- F.unit_spec.
       apply PMconstant_correct.
    -- apply (@PMmul_correct I ltbI OrderI lt_eq_lt_decI).
         exact H. exact IHn.
Qed.


Definition PMrec (n : nat) (t : @PolynomialModel I X ltbI phi F FltF) : @PolynomialModel I X ltbI phi F FltF :=
  let t' := @PMsub I ltbI X phi F FltF (PMconstant F.unit) t in
  let d' := PMnorm t' in
  @PMadd I ltbI X phi F FltF (PMgeometric n t') (PMerror_ball (F.div up (F.pow up d' (n+1)) (F.sub down F.unit d'))).

(* A lower bound on min[-1<=x<=1](1-t(x)) *)
Definition PMunit_mig t :=
   F.injR (F.sub down F.unit (PMnorm (@PMsub I ltbI X phi F FltF (PMconstant F.unit) t))).

Theorem PMrec_correct : forall (n : nat) (t : @PolynomialModel I X ltbI phi F FltF) (f : X -> R),
  (PMunit_mig t > 0) -> PMmodels D t f ->
      PMmodels D (PMrec n t) (fun x => / f(x)).
Proof.
  intros n t' f'.
  intros Hd H'.
  unfold PMunit_mig in *.
  remember (PMsub (PMconstant F.unit) t') as t.
  remember (fun x => 1 - f' x) as f.
  set (b:=PMnorm t).
  assert (F.injR b < 1) as Hb1. {
    assert (F.injR (F.unit) - F.injR (PMnorm t) > 0) as Hb'. {
      apply Rge_gt_trans with (F.injR (F.sub down F.unit (PMnorm t))).
      apply Rle_ge. apply F.sub_down_spec. exact Hd.
    }
    rewrite -> F.unit_spec in Hb'.
    apply Rplus_lt_reg_r with (-F.injR b).
    rewrite -> Rplus_opp_r. apply Rgt_lt. apply Hb'.
  }
  assert (PMmodels D t f) as H. {
    rewrite -> Heqt. rewrite -> Heqf.
    apply (@PMsub_correct I ltbI OrderI lt_eq_lt_decI).
    rewrite <- F.unit_spec.
    apply PMconstant_correct.
    exact H'.
  }
  assert (forall x, x ∈ D -> Rabs (f x) <= F.injR b) as Hfb. {
    apply PMnorm_correct. exact H.
  }
  assert (forall x, x ∈ D -> f' x > 0) as Hf0'. {
    intros x Hx.
    replace (f' x) with (1 - f x).
    assert (f x < 1) as Hf1. {
      apply Rabs_def2.
      apply Rle_lt_trans with (F.injR b).
      apply (@PMnorm_correct I ltbI X phi F FltF D). exact H. exact Hx. exact Hb1.
    }
    apply Rplus_lt_reg_r with (f x).
    rewrite -> Rplus_0_l.
    unfold Rminus.
    rewrite -> Rplus_assoc.
    rewrite -> Rplus_opp_l.
    rewrite -> Rplus_0_r.
    exact Hf1.
    assert (f x = 1 - f' x) as Hfx. { rewrite -> Heqf. reflexivity. }
    rewrite -> Hfx.
    unfold Rminus. rewrite -> Ropp_plus_distr. rewrite <- Rplus_assoc.
    rewrite -> Rplus_opp_r. rewrite -> Rplus_0_l. rewrite -> Ropp_involutive.
    reflexivity.
  }
  apply PMmodels_extensional with (fun x => /(1 - f x)).
  2: { intros x Hx. rewrite -> Heqf. field. apply Rgt_not_eq. apply Hf0'. exact Hx. }
  unfold PMrec.
  rewrite <- Heqt.
  clear H'.

  assert (0<=F.injR b) as Hb0. {
    destruct unit_dom_inhabited as [x Hx].
    apply Rle_trans with (Rabs (f x)).
    apply Rabs_pos.
    exact (Hfb x Hx).
  }
  replace (PMnorm t) with b by trivial.
  set ( e := F.div up (F.pow up b (n+1)) (F.sub down F.unit b) ).
  set (fg := fun x => Fgeometric n f x).
  set (fe := fun x => /(1-f x) - Fgeometric n f x).
  apply PMmodels_extensional with (fun x => fg x + fe x).
  - apply (@PMadd_correct I ltbI OrderI lt_eq_lt_decI).
    -- apply PMgeometric_correct. exact H.
    -- unfold PMerror_ball, PMmodels.
       simpl.
       intros x Hx.
       replace (Rabs (0 - fe x)) with (Rabs (fe x)).
       2: { unfold Rminus. rewrite -> Rplus_0_l. rewrite -> Rabs_Ropp. reflexivity. }
       set (d:=F.injR b).
       assert (forall x, x ∈ D -> Rabs (fe x) <= d^(n+1)/(1-d)) as Hde. {
         unfold fe. intros x0 Hx0. rewrite -> FRgeometric_equal. revert x0 Hx0.
         apply Fgeometric_approx.
         unfold d, b. exact Hb1.
         apply PMnorm_correct.
         exact H.
       }
       simpl.
       apply Rle_trans with (d^(n+1)/(1-d)).
       --- exact (Hde x Hx). 
       --- unfold d, e.
           apply Rle_trans with ( F.injR (F.pow up b (n + 1)) / F.injR (F.sub down F.unit b) ).
           ---- apply Rmult_le_compat.
                ----- apply pow_le. exact Hb0.
                ----- apply Rlt_le. apply Rinv_pos.
                      apply Rplus_lt_reg_r with (F.injR b). rewrite -> Rplus_0_l.
                      unfold Rminus. rewrite -> Rplus_assoc. rewrite -> Rplus_opp_l. rewrite -> Rplus_0_r. exact Hb1.
                ----- apply F.pow_up_le_spec.
                ----- apply Rinv_le_contravar.
                      apply Rlt_gt. apply Hd.
                      rewrite <- F.unit_spec. apply F.sub_down_spec.
           ---- apply Rge_le. apply F.div_up_spec.
                apply Rgt_not_eq. apply Hd. (* The inequality F.injR (F.sub down F.unit b) <> 0 is probably false. *)
  - unfold fg, fe. intros x Hx. field.
    assert (Rabs (f x) < 1) as Hfx1. {
      apply Rle_lt_trans with (F.injR b).
      apply (@PMnorm_correct I ltbI X phi F FltF D). exact H. exact Hx. exact Hb1.
    }
    assert (f x < 1 /\ -1 < f x) as Hfx0. { apply Rabs_def2. exact Hfx1. }
    lra.
Qed.

Definition PMdiv n t1 t2 := @PMmul I ltbI addI X phi F FltF t1 (PMrec n t2).

Theorem PMdiv_correct : forall n t1 t2 f1 f2,
  (PMunit_mig t2 > 0) ->
    PMmodels D t1 f1 -> PMmodels D t2 f2 ->
      PMmodels D (PMdiv n t1 t2) (fun x => f1 x / f2 x).
Proof.
  intros n t1 t2 f1 f2 Hd H1 H2.
  unfold PMdiv, Rdiv.
  apply (@PMmul_correct I ltbI OrderI lt_eq_lt_decI). exact H1.
  set ( f2s := fun x => / f2 x ).
  apply PMrec_correct. exact Hd. exact H2.
Qed.


Close Scope R_scope.

End Polynomial_Model_Divide.
