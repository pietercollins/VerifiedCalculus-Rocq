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


From Stdlib Require Import Ensembles.
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import Recdef.
From Stdlib Require Import Reals.
From Stdlib Require Import Lia.
From Stdlib Require Import Lra.

Require Import Numbers.Sum.
Require Import Numbers.Floats.

Require Import PolynomialModel.
Require Export PolynomialModelAdd.
Require Export PolynomialModelSubtract.
Require Export PolynomialModelScale.
Require Export PolynomialModelMonomialScale.
Require Export PolynomialModelMultiply.

Module PM.
Section PolynomialModelDivide_section.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Open Scope I_scope.
Infix "<" := I.lt.
Infix "<?" := I.ltb.
Close Scope I_scope.



Open Scope R_scope.

Lemma models_approximation : forall (t : PolynomialModel BsI FltF) f f' d,
  PM.models D t f -> (forall x, x ∈ D -> Rdist (f x) (f' x) <= F.injR d) ->
    PM.models D (PM.add t (PM.error_ball d)) f'.
Proof.
  unfold PM.models.
  intros t f f' d.
  intros Hf He.
  destruct t as [p e].
  intros x Hx.
  specialize (Hf x Hx).
  specialize (He x Hx).
  simpl in *.
  unfold PM.error_ball, PM.add.
  simpl.
  unfold PM.add_error. simpl.
  rewrite -> (P.add_approx_eq_nil_r p).
  rewrite -> (P.add_error_eq_nil_r p).
  simpl.
  apply Rle_trans with (Rabs (P.ax_eval p x - f x) + Rabs (f x - f' x)).
  - apply Rabs_dist_triang.
  - apply Rle_trans with (F.injR e + F.injR d).
    -- apply Rplus_le_compat. exact Hf. exact He.
    -- stepl ((F.injR e + F.injR d) + 0%R) by ring.
       rewrite <- F.null_spec.
       apply Rle_trans with (F.injR (F.add up e d) + F.injR F.null).
       --- apply Rplus_le_compat_r. apply F.add_up_le_spec.
       --- apply F.add_up_le_spec.
Qed.



Fixpoint geometric n (p : PolynomialModel BsI FltF) : PolynomialModel BsI FltF :=
  match n with
  | O => PM.constant F.unit
  | S m => PM.add (PM.constant F.unit) (PM.mul p (geometric m p))
  end
.

Theorem geometric_correct : forall n t f,
  PM.models D t f -> PM.models D (geometric n t) (Fgeometric n f).
Proof.
  intros n t f H.
  induction n.
  - simpl.
    rewrite <- F.unit_spec. apply PM.constant_correct.
  - simpl.
    apply PM.add_correct.
    -- rewrite <- F.unit_spec.
       apply PM.constant_correct.
    -- apply PM.mul_correct.
         exact H. exact IHn.
Qed.


Definition rec (n : nat) (t : PolynomialModel BsI FltF) : PolynomialModel BsI FltF :=
  let t' := PM.sub (PM.constant F.unit) t in
  let d' := PM.norm t' in
  PM.add (geometric n t') (PM.error_ball (F.div up (F.pow up d' (n+1)) (F.sub down F.unit d'))).

(* A lower bound on min[-1<=x<=1](1-t(x)) *)
Definition unit_mig t :=
   F.injR (F.sub down F.unit (PM.norm (PM.sub (PM.constant F.unit) t))).

Theorem rec_correct : forall (n : nat) (t : PolynomialModel BsI FltF) (f : X -> R),
  (unit_mig t > 0) -> PM.models D t f ->
      PM.models D (rec n t) (fun x => / f(x)).
Proof.
  intros n t' f'.
  intros Hd H'.
  unfold unit_mig in *.
  remember (PM.sub (PM.constant F.unit) t') as t.
  remember (fun x => 1 - f' x) as f.
  set (b:=PM.norm t).
  assert (F.injR b < 1) as Hb1. {
    assert (F.injR (F.unit) - F.injR (PM.norm t) > 0) as Hb'. {
      apply Rge_gt_trans with (F.injR (F.sub down F.unit (PM.norm t))).
      apply Rle_ge. apply F.sub_down_spec. exact Hd.
    }
    rewrite -> F.unit_spec in Hb'.
    apply Rplus_lt_reg_r with (-F.injR b).
    rewrite -> Rplus_opp_r. apply Rgt_lt. apply Hb'.
  }
  assert (PM.models D t f) as H. {
    rewrite -> Heqt. rewrite -> Heqf.
    apply PM.sub_correct.
    rewrite <- F.unit_spec.
    apply PM.constant_correct.
    exact H'.
  }
  assert (forall x, x ∈ D -> Rabs (f x) <= F.injR b) as Hfb. {
    apply PM.norm_correct. exact H.
  }
  assert (forall x, x ∈ D -> f' x > 0) as Hf0'. {
    intros x Hx.
    replace (f' x) with (1 - f x).
    assert (f x < 1) as Hf1. {
      apply Rabs_def2.
      apply Rle_lt_trans with (F.injR b).
      apply PM.norm_correct. exact H. exact Hx. exact Hb1.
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
  apply PM.models_extensional with (fun x => /(1 - f x)).
  2: { intros x Hx. rewrite -> Heqf. field. apply Rgt_not_eq. apply Hf0'. exact Hx. }
  unfold rec.
  rewrite <- Heqt.
  clear H'.

  assert (0<=F.injR b) as Hb0. {
    destruct I.unit_dom_inhabited as [x Hx].
    apply Rle_trans with (Rabs (f x)).
    apply Rabs_pos.
    exact (Hfb x Hx).
  }
  replace (PM.norm t) with b by trivial.
  set ( e := F.div up (F.pow up b (n+1)) (F.sub down F.unit b) ).
  set (fg := fun x => Fgeometric n f x).
  set (fe := fun x => /(1-f x) - Fgeometric n f x).
  apply PM.models_extensional with (fun x => fg x + fe x).
  - apply PM.add_correct.
    -- apply geometric_correct. exact H.
    -- unfold PM.error_ball, PM.models.
       simpl.
       intros x Hx.
       replace (Rabs (0 - fe x)) with (Rabs (fe x)).
       2: { unfold Rminus. rewrite -> Rplus_0_l. rewrite -> Rabs_Ropp. reflexivity. }
       set (d:=F.injR b).
       assert (forall x, x ∈ D -> Rabs (fe x) <= d^(n+1)/(1-d)) as Hde. {
         unfold fe. intros x0 Hx0. rewrite -> FRgeometric_equal. revert x0 Hx0.
         apply Fgeometric_approx.
         unfold d, b. exact Hb1.
         apply PM.norm_correct.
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
      apply PM.norm_correct. exact H. exact Hx. exact Hb1.
    }
    assert (f x < 1 /\ -1 < f x) as Hfx0. { apply Rabs_def2. exact Hfx1. }
    lra.
Qed.

Definition div n (t1 t2 : PolynomialModel BsI FltF) := PM.mul t1 (rec n t2).

Theorem div_correct : forall n t1 t2 f1 f2,
  (unit_mig t2 > 0) ->
    PM.models D t1 f1 -> PM.models D t2 f2 ->
      PM.models D (div n t1 t2) (fun x => f1 x / f2 x).
Proof.
  intros n t1 t2 f1 f2 Hd H1 H2.
  unfold div, Rdiv.
  apply PM.mul_correct. exact H1.
  set ( f2s := fun x => / f2 x ).
  apply rec_correct. exact Hd. exact H2.
Qed.


Close Scope R_scope.

End PolynomialModelDivide_section.
End PM.