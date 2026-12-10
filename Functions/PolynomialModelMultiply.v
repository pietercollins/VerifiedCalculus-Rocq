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


Require Export PolynomialModels.
Require Export PolynomialModelAdd.
Require Export PolynomialModelScale.
Require Export PolynomialModelMonomialScale.

From Stdlib Require Import Ensembles.
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import NArith.

From Stdlib Require Import Lia.
From Stdlib Require Import Lra.


Section Polynomial_Model_Multiply.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.

Context `{D : Ensemble X}.
Axiom unit_dom : forall (i : I) (x : X), (x ∈ D) -> (Rabs (phi i x) <= 1)%R. 
Axiom basis_add : forall (i1 i2 : I) (x : X), I.phi (I.add i1 i2) x = (I.phi i1 x) * (I.phi i2 x).

Open Scope I_scope.
Infix "<" := I.lt.
Infix "<?" := I.ltb.
Infix "+" := I.add.
Close Scope I_scope.

Function Pmul (p1 p2 : Polynomial BsI FltF)
    {measure (fun p => length p) p1} : PolynomialModel BsI FltF :=
  match p1 with
  | nil => PMzero
  | t0 :: p1' =>
        PMadd (PMscal (snd t0) (PMmonomial_scale (fst t0) {| polynomial:=p2; error:=F.null |}))
                          (Pmul (tail p1) p2)
  end.
Proof.
 intros; simpl; lia.
Defined.





Open Scope R_scope.

Lemma Pmul_nil : forall (p2 : Polynomial BsI FltF),
  Pmul nil p2 = PMzero.
Proof.
 intros p2; rewrite Pmul_equation; trivial.
Qed.

Lemma Pmul_cons : forall t0 p1 p2,
  Pmul (t0 :: p1) p2 =
    PMadd (PMscal (snd t0) (PMmonomial_scale (fst t0) {| polynomial:=p2; error:=F.null |}))
          (Pmul p1 p2).
Proof.
 intros t0 p1 p2; rewrite Pmul_equation; trivial.
Qed.


Theorem Pmul_correct : forall (p1 p2 : Polynomial BsI FltF),
  PMmodels D (Pmul p1 p2) (fun x=> (Pax_eval p1 x) * (Pax_eval p2 x)).
Proof.
  intros p1 p2.
  induction p1 as [|t0 p1'].
  - simpl in *.
    rewrite Pmul_nil.
    apply PMmodels_extensional with (f1:=fun x=> 0).
    2: intros; simpl; ring.
    intros x _; simpl.
    stepl (Rabs 0); [|f_equal; simpl; ring]; rewrite F.null_spec; rewrite Rabs_R0; auto with real.
  - destruct t0 as (a0,c0).
    rewrite Pmul_cons.
    simpl.
    set (p1 := p1' : Polynomial BsI FltF).

    apply PMmodels_extensional with 
      (f1 := fun x=> ((F.injR c0)*((phi a0 x)*(Pax_eval p2 x))) + ((Pax_eval p1 x))*(Pax_eval p2 x)) .
    2: { intros; simpl. ring. }
    apply PMadd_correct.
    2: apply IHp1'.
    apply PMscal_correct; apply PMmonomial_scale_correct.
    unfold PMmodels.
    intros x _; simpl.
    stepl (Rabs 0).
    -- rewrite F.null_spec; rewrite Rabs_R0; auto with real.
    -- f_equal. apply eq_sym. apply Rminus_diag_eq. trivial.
Qed.


Theorem Pscale_norm_error : forall (t1 t2 : PolynomialModel BsI FltF) f1 f2,
  PMmodels D t1 f1 -> PMmodels D t2 f2 ->
    PMmodels D {| polynomial := nil;
                error := (F.add_up (Pscale_norm t1.(error) t2.(polynomial))
                              (F.add_up (Pscale_norm t2.(error) t1.(polynomial))
                                      (F.mul_up t1.(error) t2.(error))))
           |}
 (fun x=> (Pdifference t1.(polynomial) f1 x)*(Pax_eval t2.(polynomial) x) +
          (Pdifference t2.(polynomial) f2 x)*(Pax_eval t1.(polynomial) x) +
          (Pdifference t1.(polynomial) f1 x)*(Pdifference t2.(polynomial) f2 x) ) .
Proof.
  intros t1 t2 f1 f2 H1 H2 x Hx.
  specialize (H1 x Hx); specialize (H2 x Hx).
  simpl in *.
  rewrite <- Rabs_Ropp.
(*
  remember t1.(spolynomial) as sp1.
  remember t2.(spolynomial) as sp2.
*)
  stepl (Rabs ( (Pdifference t1.(polynomial) f1 x)*(Pax_eval t2.(polynomial) x) +
                ( (Pdifference t2.(polynomial) f2 x)*(Pax_eval t1.(polynomial) x) +
                  (Pdifference t1.(polynomial) f1 x)*(Pdifference t2.(polynomial) f2 x) ))) by (f_equal; simpl; ring).
  apply Rle_trans with (    Rabs (Pdifference t1.(polynomial) f1 x * Pax_eval t2.(polynomial) x) +
                               (Rabs ( (Pdifference t2.(polynomial) f2 x * Pax_eval t1.(polynomial) x) +
                                        (Pdifference t1.(polynomial) f1 x * Pdifference t2.(polynomial) f2 x) ))); [apply Rabs_triang|].
  apply Rle_trans with (    Rabs (Pdifference t1.(polynomial) f1 x * Pax_eval t2.(polynomial) x) +
                            (Rabs (Pdifference t2.(polynomial) f2 x * Pax_eval t1.(polynomial) x) +
                             Rabs (Pdifference t1.(polynomial) f1 x * Pdifference t2.(polynomial) f2 x))); [apply Rplus_le_compat_l;apply Rabs_triang|].
  apply Rle_trans with  (F.injR (Pscale_norm t1.(error) t2.(polynomial)) +
                         F.injR (F.add_up (Pscale_norm t2.(error) t1.(polynomial))
                                       (F.mul_up t1.(error) t2.(error)))); [|apply Rge_le; apply F.add_up_spec].
  apply Rle_trans with  (F.injR (Pscale_norm t1.(error) t2.(polynomial)) +
                         (F.injR (Pscale_norm t2.(error) t1.(polynomial)) +
                          F.injR (F.mul_up t1.(error) t2.(error)))); [|apply Rplus_le_compat_l; apply F.add_up_le_spec].
  assert (Hpd1:Rabs (Pdifference t1.(polynomial) f1 x) <= F.injR t1.(error));
   [unfold Pdifference; rewrite <- Rabs_Ropp; stepl (Rabs (Pax_eval t1.(polynomial) x - f1 x)); trivial; f_equal; destruct t1; simpl; ring|].
  assert (Hpd2:Rabs (Pdifference t2.(polynomial) f2 x) <= F.injR t2.(error));
   [unfold Pdifference; rewrite <- Rabs_Ropp; stepl (Rabs (Pax_eval t2.(polynomial) x - f2 x)); trivial; f_equal; destruct t2; simpl; ring|].
  repeat apply Rplus_le_compat; unfold Pscale_norm; rewrite Rabs_mult.
  apply Rle_trans with ( (F.injR t1.(error))*(F.injR (Pnorm t2.(polynomial)))). {
    apply Rmult_le_compat; try apply Rabs_pos; trivial.
    now apply (Pnorm_correct unit_dom _ x Hx). }
   apply Rle_trans with ( (F.injR t1.(error))*(F.injR (Pnorm t2.(polynomial)))); [| apply F.mul_up_le_spec].
   apply Rle_refl.
   apply Rle_trans with ( (F.injR t2.(error))*(F.injR (Pnorm t1.(polynomial)))); [| apply F.mul_up_le_spec].
   apply Rmult_le_compat; try apply Rabs_pos; trivial; apply (Pnorm_correct unit_dom _ x Hx); trivial.
   apply Rle_trans with ( (F.injR t1.(error))*(F.injR t2.(error))); [| apply F.mul_up_le_spec].
   apply Rmult_le_compat; try apply Rabs_pos; trivial.
Qed.


Definition PMmul (t1 t2 : PolynomialModel BsI FltF) : PolynomialModel BsI FltF :=
    PMadd (Pmul t1.(polynomial) t2.(polynomial))
               {| polynomial := nil
                ; error:=  (F.add_up (Pscale_norm t1.(error) t2.(polynomial))
                                   (F.add_up (Pscale_norm t2.(error) t1.(polynomial))
                                           (F.mul_up t1.(error) t2.(error)))) |}.

Theorem PMmul_correct : forall (t1 t2 : PolynomialModel BsI FltF) (f1 f2 : X -> R),
  PMmodels D t1 f1 -> PMmodels D t2 f2 -> PMmodels D (PMmul t1 t2) (fun x=> (f1 x) * (f2 x)).
Proof.
  intros t1 t2 f1 f2 H1 H2.

  apply PMmodels_extensional with (f1:=fun x=>
               (Pax_eval t1.(polynomial) x)*(Pax_eval t2.(polynomial) x) +
                ( (Pdifference t1.(polynomial) f1 x)*(Pax_eval t2.(polynomial) x) +
                 (Pdifference t2.(polynomial) f2 x)*(Pax_eval t1.(polynomial) x) +
                   (Pdifference t1.(polynomial) f1 x)*(Pdifference t2.(polynomial) f2 x) ) ).
  2:intros x Hx; unfold Pdifference; ring.
  unfold PMmul.
  apply PMadd_correct.
  apply Pmul_correct.
  apply (Pscale_norm_error t1 t2 f1 f2 H1 H2).
Qed.

Close Scope R_scope.

End Polynomial_Model_Multiply.
