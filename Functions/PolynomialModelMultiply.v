(******************************************************************************
 *  Functions/PolynomialModelsMultiply.v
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
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import NArith.
From Stdlib Require Import Reals.

From Stdlib Require Import Lia.
From Stdlib Require Import Lra.

Require Import Numbers.Floats.
Require Import PolynomialModel.
Require Import PolynomialModelAdd.
Require Import PolynomialModelScale.
Require Import PolynomialModelMonomialScale.

Module P.
Section PolynomialMultiply_section.
Import PolynomialModel.P(ax_eval).

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.


Open Scope I_scope.
Infix "<" := I.lt.
Infix "<?" := I.ltb.
Infix "+" := I.add.
Close Scope I_scope.

Function mul (p1 p2 : Polynomial BsI FltF)
    {measure (fun p => length p) p1} : PolynomialModel BsI FltF :=
  match p1 with
  | nil => PM.zero
  | t0 :: p1' =>
        PM.add (PM.scal (snd t0) (PM.monomial_scale (fst t0) {| polynomial:=p2; error:=F.null |}))
                          (mul (tail p1) p2)
  end.
Proof.
 intros; simpl; lia.
Defined.





Open Scope R_scope.

Lemma mul_nil : forall (p2 : Polynomial BsI FltF),
  mul nil p2 = PM.zero.
Proof.
 intros p2; rewrite mul_equation; trivial.
Qed.

Lemma mul_cons : forall t0 p1 p2,
  mul (t0 :: p1) p2 =
    PM.add (PM.scal (snd t0) (PM.monomial_scale (fst t0) {| polynomial:=p2; error:=F.null |}))
          (mul p1 p2).
Proof.
 intros t0 p1 p2; rewrite mul_equation; trivial.
Qed.


Theorem mul_correct : forall (p1 p2 : Polynomial BsI FltF),
  PM.models D (mul p1 p2) (fun x=> (ax_eval p1 x) * (ax_eval p2 x)).
Proof.
  intros p1 p2.
  induction p1 as [|t0 p1'].
  - simpl in *.
    rewrite mul_nil.
    apply PM.models_extensional with (f1:=fun x=> 0).
    2: intros; simpl; ring.
    intros x _; simpl.
    stepl (Rabs 0); [|f_equal; simpl; ring]; rewrite F.null_spec; rewrite Rabs_R0; auto with real.
  - destruct t0 as (a0,c0).
    rewrite mul_cons.
    simpl.
    set (p1 := p1' : Polynomial BsI FltF).

    apply PM.models_extensional with 
      (f1 := fun x=> ((F.injR c0)*((phi a0 x)*(ax_eval p2 x))) + ((ax_eval p1 x))*(ax_eval p2 x)) .
    2: { intros; simpl. ring. }
    apply PM.add_correct.
    2: apply IHp1'.
    apply PM.scal_correct; apply PM.monomial_scale_correct.
    unfold PM.models.
    intros x _; simpl.
    stepl (Rabs 0).
    -- rewrite F.null_spec; rewrite Rabs_R0; auto with real.
    -- f_equal. apply eq_sym. apply Rminus_diag_eq. trivial.
Qed.


End PolynomialMultiply_section.
End P.


Module PM.
Section PolynomialModelMultiply_section.

Import PolynomialModel.PM(models,models_extensional).

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Local Definition scale_norm e sp := F.mul_up e (P.norm sp).

Local Theorem scale_norm_error : forall (t1 t2 : PolynomialModel BsI FltF) f1 f2,
  models D t1 f1 -> models D t2 f2 ->
    models D {| polynomial := nil;
                error := (F.add_up (F.mul up t1.(error) (P.norm t2.(polynomial)))
                              (F.add_up (F.mul up t2.(error) (P.norm t1.(polynomial)))
                                      (F.mul_up t1.(error) t2.(error))))
           |}
 (fun x=> (P.difference t1.(polynomial) f1 x)*(P.ax_eval t2.(polynomial) x) +
          (P.difference t2.(polynomial) f2 x)*(P.ax_eval t1.(polynomial) x) +
          (P.difference t1.(polynomial) f1 x)*(P.difference t2.(polynomial) f2 x) ) .
Proof.
  intros t1 t2 f1 f2 H1 H2 x Hx.
  specialize (H1 x Hx); specialize (H2 x Hx).
  simpl in *.
  rewrite <- Rabs_Ropp.
(*
  remember t1.(spolynomial) as sp1.
  remember t2.(spolynomial) as sp2.
*)
  stepl (Rabs ( (P.difference t1.(polynomial) f1 x)*(P.ax_eval t2.(polynomial) x) +
                ( (P.difference t2.(polynomial) f2 x)*(P.ax_eval t1.(polynomial) x) +
                  (P.difference t1.(polynomial) f1 x)*(P.difference t2.(polynomial) f2 x) ))) by (f_equal; simpl; ring).
  apply Rle_trans with (    Rabs (P.difference t1.(polynomial) f1 x * P.ax_eval t2.(polynomial) x) +
                               (Rabs ( (P.difference t2.(polynomial) f2 x * P.ax_eval t1.(polynomial) x) +
                                        (P.difference t1.(polynomial) f1 x * P.difference t2.(polynomial) f2 x) ))); [apply Rabs_triang|].
  apply Rle_trans with (    Rabs (P.difference t1.(polynomial) f1 x * P.ax_eval t2.(polynomial) x) +
                            (Rabs (P.difference t2.(polynomial) f2 x * P.ax_eval t1.(polynomial) x) +
                             Rabs (P.difference t1.(polynomial) f1 x * P.difference t2.(polynomial) f2 x))); [apply Rplus_le_compat_l;apply Rabs_triang|].
  apply Rle_trans with  (F.injR (scale_norm t1.(error) t2.(polynomial)) +
                         F.injR (F.add_up (scale_norm t2.(error) t1.(polynomial))
                                       (F.mul_up t1.(error) t2.(error)))); [|apply Rge_le; apply F.add_up_spec].
  apply Rle_trans with  (F.injR (scale_norm t1.(error) t2.(polynomial)) +
                         (F.injR (scale_norm t2.(error) t1.(polynomial)) +
                          F.injR (F.mul_up t1.(error) t2.(error)))); [|apply Rplus_le_compat_l; apply F.add_up_le_spec].
  assert (Hpd1:Rabs (P.difference t1.(polynomial) f1 x) <= F.injR t1.(error));
   [unfold P.difference; rewrite <- Rabs_Ropp; stepl (Rabs (P.ax_eval t1.(polynomial) x - f1 x)); trivial; f_equal; destruct t1; simpl; ring|].
  assert (Hpd2:Rabs (P.difference t2.(polynomial) f2 x) <= F.injR t2.(error));
   [unfold P.difference; rewrite <- Rabs_Ropp; stepl (Rabs (P.ax_eval t2.(polynomial) x - f2 x)); trivial; f_equal; destruct t2; simpl; ring|].
  repeat apply Rplus_le_compat; unfold scale_norm; rewrite Rabs_mult.
  apply Rle_trans with ( (F.injR t1.(error))*(F.injR (P.norm t2.(polynomial)))). {
    apply Rmult_le_compat; try apply Rabs_pos; trivial.
    now apply (P.norm_correct I.unit_dom _ x Hx). }
   apply Rle_trans with ( (F.injR t1.(error))*(F.injR (P.norm t2.(polynomial)))); [| apply F.mul_up_le_spec].
   apply Rle_refl.
   apply Rle_trans with ( (F.injR t2.(error))*(F.injR (P.norm t1.(polynomial)))); [| apply F.mul_up_le_spec].
   apply Rmult_le_compat; try apply Rabs_pos; trivial; apply (P.norm_correct I.unit_dom _ x Hx); trivial.
   apply Rle_trans with ( (F.injR t1.(error))*(F.injR t2.(error))); [| apply F.mul_up_le_spec].
   apply Rmult_le_compat; try apply Rabs_pos; trivial.
Qed.


Definition mul (t1 t2 : PolynomialModel BsI FltF) : PolynomialModel BsI FltF :=
    PM.add (P.mul t1.(polynomial) t2.(polynomial))
               {| polynomial := nil
                ; error:=  (F.add_up (F.mul_up t1.(error) (P.norm t2.(polynomial)))
                                   (F.add_up (F.mul_up t2.(error) (P.norm t1.(polynomial)))
                                           (F.mul_up t1.(error) t2.(error)))) |}.

Theorem mul_correct : forall (t1 t2 : PolynomialModel BsI FltF) (f1 f2 : X -> R),
  models D t1 f1 -> models D t2 f2 -> models D (mul t1 t2) (fun x=> (f1 x) * (f2 x)).
Proof.
  intros t1 t2 f1 f2 H1 H2.

  apply models_extensional with (f1:=fun x=>
               (P.ax_eval t1.(polynomial) x)*(P.ax_eval t2.(polynomial) x) +
                ( (P.difference t1.(polynomial) f1 x)*(P.ax_eval t2.(polynomial) x) +
                 (P.difference t2.(polynomial) f2 x)*(P.ax_eval t1.(polynomial) x) +
                   (P.difference t1.(polynomial) f1 x)*(P.difference t2.(polynomial) f2 x) ) ).
  2:intros x Hx; unfold P.difference; ring.
  unfold mul.
  apply PM.add_correct.
  apply P.mul_correct.
  apply (scale_norm_error t1 t2 f1 f2 H1 H2).
Qed.

Close Scope R_scope.

End PolynomialModelMultiply_section.
End PM.