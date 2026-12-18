(******************************************************************************
 *  Functions/PolynomialModelsScale.v
 *
 *  Copyright 2010 Milad Niqui
 *            2023 Pieter Collins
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
From Stdlib Require Import List.
From Stdlib Require Import Reals.
From Stdlib Require Import Sets.Relations_1.

Require Import Numbers.Floats.
Require Import PolynomialModel.

From Stdlib Require Import Recdef.
From Stdlib Require Import Lia.
From Stdlib Require Import Lra.


Module P.
Section PolynomialScale_section.

Import PolynomialModel.P(ax_eval).

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Open Scope I_scope.
Infix "<" := I.lt.
Infix "<?" := I.ltb.
Close Scope I_scope.

Open Scope R_scope.


Fixpoint scal c p : Polynomial BsI FltF :=
  match p with
  | nil => nil
  | fn :: p' => ( fst fn , F.mul_near c (snd fn)) :: scal c p'
  end.


Lemma scal_eq_nil : forall c, scal c nil = nil.
Proof.
  intros; trivial.
Qed.

Lemma scal_eq_cons : forall c fn p, scal c (fn :: p) = (fst fn , F.mul_near c (snd fn)) :: scal c p.
Proof.
  intros; trivial.
Qed.

Lemma scal_sorted : forall c p, I.is_sorted_fst p -> I.is_sorted_fst (scal c p).
Proof.
  intros c;
  induction p as [|a0 [|a1 p]].
    (* nil *)
    intros H; trivial.
    (* a :: nil *)
    intros H_a; constructor 2.
    (* a :: p *)
    intros H_aap.
    assert (H_ap:I.is_sorted_fst (a1 :: p)); [apply is_sorted_fst_cons_tail with (fst a0, snd a0); rewrite <- (surjective_pairing); exact H_aap|].
  rewrite scal_eq_cons.
    apply (is_sorted_fst_cons (fst a0,F.mul_near c (snd a0)) (scal c (a1 :: p))
                         (fst a1, F.mul_near c (snd a1)) ); trivial.
      inversion H_aap; injection H1; intros; subst a1; trivial.
      apply IHp; assumption.
Qed.

Definition scal_error c : list (I * F) -> F :=
  fold_right (fun nf=> F.add_up (F.div2_up (F.sub_up (F.mul_up c (snd nf)) (F.mul_down c (snd nf))))) F.null.

Lemma scal_error_nonneg : forall c (p : Polynomial BsI FltF), 0<= F.injR (scal_error c p).
Proof.
 intros c p; induction p; simpl in *.
  simpl; rewrite -> F.null_spec; auto with real.

  apply Rle_trans with (F.injR (F.div2_up (F.sub_up (F.mul_up c (snd a)) (F.mul_down c (snd a)))) +
                        F.injR (scal_error c p)); [|apply Rge_le; apply F.add_up_spec].
   apply Rplus_le_le_0_compat.
     generalize (snd a); intros x.

     apply Rle_trans with (Rabs ( (F.injR  (F.mul near c x))- ((F.injR c)*(F.injR x)) )).
       - apply Rabs_pos.
       - unfold F.mul_up, F.mul_down.
         replace (F.mul) with (F.apply Mul).
         replace (Rmult) with (Rapply Mul).
         apply F.op_near_up_down_sub_hlf_up_spec.
         trivial. trivial.

     - apply IHp; assumption.
Qed.

Lemma scal_error_correct : forall c (p :Polynomial BsI FltF) x, x ∈ D ->
   Rabs ((F.injR c)*ax_eval p x - ax_eval (scal c p) x) <=
        F.injR (scal_error c p).
Proof.
  intros c p.
  induction p; intros x Hx; simpl in *.
    stepl 0; [ rewrite F.null_spec; lra | symmetry; stepl (Rabs 0); [apply Rabs_R0|f_equal; unfold ax_eval; simpl; ring]].

(*
  assert (H_p:is_sorted_fst p); [apply is_sorted_fst_cons_inv with (fst a) (snd a); rewrite <- (surjective_pairing); exact H|].
*)
  apply Rle_trans with ( (F.injR (F.div2_up (F.sub_up (F.mul_up c (snd a)) (F.mul_down c (snd a)))) +
                                F.injR (scal_error c p))).
   2: apply Rge_le. 2: apply F.add_up_spec.

   stepl (Rabs ( ( (F.injR c * (F.injR (snd a))) - (F.injR (F.mul_near c (snd a))) ) * (phi (fst a) x) +
                 (F.injR c * ax_eval p x - ax_eval (scal c p) x) )).
    2: unfold ax_eval; f_equal; simpl; auto; ring.
    apply Rle_trans with
     (Rabs (F.injR c * F.injR (snd a) - F.injR (F.mul_near c (snd a))) * Rabs (phi (fst a) x) +
      Rabs (F.injR c * ax_eval p x - ax_eval (scal c p) x));
     [rewrite <- Rabs_mult; apply Rabs_triang|].
    apply Rplus_le_compat; [| apply (IHp _ Hx)].
    rewrite Rabs_minus_sym.
     apply Rle_trans with (Rabs (F.injR (F.mul_near c (snd a)) - F.injR c * F.injR (snd a)) ).
     assert (Rabs (phi (fst a) x) <= 1) as H_xn. {
        exact (I.unit_dom (fst a) x Hx). } 
     stepr ((Rabs (F.injR (F.mul_near c (snd a)) - F.injR c * F.injR (snd a)))*1) by ring.
     apply Rmult_le_compat_l; trivial; apply Rabs_pos.
  unfold F.mul_up, F.mul_down, F.mul_near.
  replace F.mul with (F.apply Mul); [|trivial]. replace Rmult with (Rapply Mul); [|trivial].
  apply F.op_near_up_down_sub_hlf_up_spec.
Qed.

End PolynomialScale_section.
End P.

Module PM.
Section PolynomialModelScale_section.

Import PolynomialModel.PM(models).

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation D := I.D.


Definition scal_error (c : F) (t : PolynomialModel BsI FltF) : F :=
  F.add_up (F.mul_up (F.abs_exact c) t.(error)) (P.scal_error c t.(polynomial)).

Definition scal (c:F) (t : PolynomialModel BsI FltF) : PolynomialModel BsI FltF :=
  {| polynomial := P.scal c t.(polynomial);
     error := scal_error c t |}.

Theorem scal_correct : forall (c:F) (t : PolynomialModel BsI FltF) (f : X -> R),
  models D t f -> models D (scal c t) (fun x=> (F.injR c) * f(x)).
Proof.
 intros c t f H x hyp_x.
 specialize (H x hyp_x).
 assert (H_sum_err_nonneg:= P.scal_error_nonneg c t.(polynomial)).
 apply Rle_trans with (Rabs (F.injR c) * F.injR (error t) + F.injR (P.scal_error c t.(polynomial))).

  2:apply Rle_trans with (Rabs (F.injR c) * F.injR (error t) + F.injR (P.scal_error c t.(polynomial)));
     [ apply Rplus_le_compat_l
     ; generalize (F.injR (P.scal_error c (polynomial t))) H_sum_err_nonneg; intros r H_r; lra
     | rewrite <- F.abs_exact_spec;
       apply Rle_trans with (F.injR (F.mul_up (F.abs c) (error t)) + F.injR (P.scal_error c (polynomial t)));
       [ apply Rplus_le_compat_r; apply Rge_le; apply F.mul_up_spec
       | apply Rge_le; apply F.add_up_spec
       ]
      ].

  destruct t as [p e].
  simpl in *.
  set (p_x:= P.ax_eval p x) in *.
  set (cp_x:= P.ax_eval (P.scal c p) x).
  rewrite Rabs_minus_sym.
  stepl ( Rabs ( (F.injR c) * f(x)  - (F.injR c) * p_x + ( (F.injR c) * p_x - cp_x) )); [|f_equal; ring].
  apply Rle_trans with ( Rabs ( (F.injR c) * f(x)  - (F.injR c) * p_x ) + Rabs ( (F.injR c) * p_x - cp_x));
    [apply Rabs_triang |].
  apply Rplus_le_compat.
   stepl ( Rabs(F.injR c) * Rabs (f(x) - p_x));
   [ rewrite Rabs_minus_sym; apply Rmult_le_compat_l; trivial; apply Rabs_pos
   | rewrite <- Rabs_mult; f_equal; auto; ring
   ].
   apply P.scal_error_correct; assumption.
Qed.

Close Scope R_scope.

End PolynomialModelScale_section.
End PM.