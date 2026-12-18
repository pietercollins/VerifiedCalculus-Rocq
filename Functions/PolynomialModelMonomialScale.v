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
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import NArith.
From Stdlib Require Import Reals.

Require Import Words.
Require Import Floats.
Require Import PolynomialModel.

From Stdlib Require Import Lra.

Module P.
Section PolynomialMonomialScale_section.
Import PolynomialModel.P(ax_eval,ax_eval_cons).

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Open Scope I_scope.

Infix "<" := I.lt.
Infix "<?" := I.ltb.
Infix "+" := I.add.


(* Add a to each index of p *)
Fixpoint monomial_scale (a : I) (p : list (I*F)) : list (I*F) :=
    match p with
    | nil => nil
    | t0 :: p1 => ( a + fst t0 , snd t0) :: monomial_scale a p1
    end.

Lemma monomial_scale_nil : forall n, monomial_scale n nil = nil.
Proof.
 intros; trivial.
Qed.

Lemma monomial_scale_cons : forall a t0 p1, 
  monomial_scale a (t0 :: p1) = ( a + fst t0 , snd t0) :: monomial_scale a p1.
Proof.
 intros; trivial.
Qed.

Lemma monomial_scale_sorted : forall a p, 
  I.is_sorted_fst p -> I.is_sorted_fst (monomial_scale a p).
Proof.
 intros a;
 induction p as [|t0 [|t1 p2]].
  (* nil *)
  intros H; trivial.
  (* a :: nil *)
  intros H_a; constructor 2.
  (* a :: p *)
  intros H_aap.
  assert (H_ap:I.is_sorted_fst (t1 :: p2)); [apply is_sorted_fst_cons_tail with (fst t0,snd t0); rewrite <- (surjective_pairing); exact H_aap|].
  rewrite monomial_scale_cons.
  apply (is_sorted_fst_cons (a+(fst t0),snd t0) (monomial_scale a (t1 :: p2))
                         (a+(fst t1),snd t1) ); trivial.
   2: inversion H_aap; injection H1; intros; subst t1; trivial; apply IHp; assumption.
   simpl.
   apply I.add_lt_mono_l. exact (is_sorted_fst_cons_head _ _ _ H_aap).
Qed.

Close Scope I_scope.


Open Scope R_scope.

Lemma monomial_scale_ax_eval : forall (b : I) (p : list (I * F)) (x : X),
               P.ax_eval (monomial_scale b p) x = phi b x * ax_eval p x.
Proof.
  intros b p x.
  induction p as [|(a0,c0) p1].
  - simpl. ring.
  - rewrite -> monomial_scale_cons.
    rewrite -> ax_eval_cons.
    rewrite -> ax_eval_cons.
    rewrite -> IHp1; clear IHp1.
    simpl.
    remember (ax_eval p1 x) as p1x; clear Heqp1x.
    rewrite -> I.basis_add.
    ring.
Qed.

End PolynomialMonomialScale_section.
End P.


Module PM.
Section PolynomialModelMonomialScale_section.
Import PolynomialModel.PM(models,error_nonneg).

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.


Definition monomial_scale (a : I) (t : PolynomialModel BsI FltF) : PolynomialModel BsI FltF :=
 {| polynomial := P.monomial_scale a t.(polynomial)
  ; error := t.(error) |}.

Theorem monomial_scale_correct : forall a t f, models D t f ->
     models D (monomial_scale a t) (fun x => (phi a x)* f(x)).
Proof.
  intros a t f H x Hx.
  assert (H_err_nonneg:=error_nonneg t f H).
  specialize (H x Hx).
  stepl (Rabs ((phi a x)*((P.ax_eval t.(polynomial) x)-(f x)))).
  - apply Rle_trans with (Rabs ((phi a x) * F.injR (error t))).
    --  do 2 rewrite Rabs_mult; apply Rmult_le_compat_l;
        [ apply Rabs_pos
          | apply Rle_trans with (F.injR (error t)); trivial; apply Rle_abs].
    -- rewrite Rabs_mult.
       rewrite (Rabs_pos_eq (F.injR (error t)) H_err_nonneg).
       stepr (1* (F.injR (error t))) by (simpl; ring).
       apply Rmult_le_compat_r; trivial.
       exact (I.unit_dom _ _ Hx).
  - destruct t as [p e]. simpl in *.
  set (p_x:= P.ax_eval p x) in *.
  set (x_a_p_x:= P.ax_eval (P.monomial_scale a p) x).
  f_equal.
  assert(H_ev:x_a_p_x= (phi a x)*p_x); [subst x_a_p_x; subst p_x; simpl in *; apply P.monomial_scale_ax_eval|].
  rewrite H_ev; ring.
Qed.

End PolynomialModelMonomialScale_section.
End PM.