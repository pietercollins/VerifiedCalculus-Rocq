(******************************************************************************
 *  Functions/PolynomialModelsSubtract.v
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
From Stdlib Require Import List.
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import Reals.

Require Import Numbers.Floats.
Require Import PolynomialModel.
Require Import PolynomialModelAdd.


Module P.
Section PolynomialSubtract_section.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Open Scope I_scope.
Infix "<" := I.lt.
Infix "<?" := I.ltb.
Close Scope I_scope.

Fixpoint neg (p : Polynomial BsI FltF) : Polynomial BsI FltF :=
  match p with
  | nil => nil
  | (i0,c0) :: p1 => (i0, F.neg c0) :: (neg p1)
  end.

Lemma neg_eq_nil : neg nil = nil.
Proof.
  intros. trivial.
Qed.

Lemma neg_eq_cons : forall a0 p1,
  neg (a0::p1) = (fst a0, F.neg (snd a0)) :: neg p1.
Proof.
  intros. destruct a0. trivial.
Qed.

Proposition is_sorted_neg : forall p,
  I.is_sorted_fst p -> I.is_sorted_fst (neg p).
Proof.
  intros p.
  induction p as [|a0 p1].
  - simpl. tauto.
  - destruct a0 as [m0 c0].
    destruct p1 as [|a1 p2].
    -- intros Hs. simpl. apply is_sorted_fst_one.
    -- destruct a1 as [m1 c1].
       intros Hs.
       simpl.
       apply (is_sorted_fst_cons _ _ (m1,F.neg c1)).
       --- trivial.
       --- simpl.
           apply (is_sorted_fst_cons_head _ _ _ Hs).
       --- set (a1 := (m1,c1)).
           replace (m1, F.neg c1) with (fst a1, F.neg (snd a1)) by trivial.
           rewrite <- neg_eq_cons.
           apply IHp1.
           apply (is_sorted_fst_cons_tail (m0,c0)).
           exact Hs.
Qed.

Close Scope R_scope.

End PolynomialSubtract_section.
End P.


Module PM.
Section PolynomialModelSubtract_section.

Import PolynomialModel.PM(models).
Import PolynomialModelAdd.PM(add,add_correct).

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Definition neg (t : PolynomialModel BsI FltF) : PolynomialModel BsI FltF :=
  {| polynomial := P.neg t.(polynomial);
     error := t.(error) |}.

Theorem neg_correct : forall t f,
  models D t f -> models D (neg t) (fun x => - (f x)).
Proof.
  intros t.
  destruct t as [p e].
  induction p as [|a0 p1].
  - unfold neg, models. simpl.
    intros f H x Hx.
    specialize (H x Hx).
    rewrite -> Rminus_0_l in *.
    rewrite -> Rabs_Ropp.
    exact H.
  - destruct a0 as [m0 c0].
    intros f H x Hx.
    set (f1 := fun x => f x - (F.injR c0) * phi m0 x).
    assert (f x = (F.injR c0) * phi m0 x + f1 x) as Hf1 by (unfold f1; field).
    specialize (IHp1 f1).
    unfold neg, models in *.
    simpl in *.
    replace (F.injR (F.neg c0) * phi m0 x +
              P.ax_eval (P.neg p1) x - - f x)
      with (P.ax_eval (P.neg p1) x - - f1 x)
      by (rewrite -> Hf1; rewrite -> F.neg_exact_spec; field).
      apply IHp1; [|exact Hx].
      intros x' Hx'.
      replace (P.ax_eval p1 x' - f1 x') with 
        (F.injR (snd (m0, c0)) * phi (fst (m0, c0)) x' + P.ax_eval p1 x' - f x').
      apply H; exact Hx'.
      unfold f1; simpl; field.
Qed.



Definition sub (t1 t2 : PolynomialModel BsI FltF) := add t1 (neg t2).

Theorem sub_correct : forall t1 t2 f1 f2,
  models D t1 f1 -> models D t2 f2 -> models D (sub t1 t2) (fun x => f1 x - f2 x).
Proof.
  intros t1 t2 f1 f2 H1 H2.
  unfold sub, Rminus.
  apply add_correct.
  - exact H1.
  - apply neg_correct. exact H2.
Qed.

End PolynomialModelSubtract_section.
End PM.
