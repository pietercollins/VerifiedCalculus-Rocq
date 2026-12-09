(******************************************************************************
 *  Numbers/TightBounds.v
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

From Stdlib Require Import Lra.
From Stdlib Require Import Reals.

Require Import Dyadic.
Require Import FixedDyadicFloat.
Require Export Bounds.

Open Scope R_scope.

Import Bounds.Bnds.

Print and.

Definition refines {n1 n2 : nat} (x1 : Bounds (FixedDyadic n1)) (x2 : Bounds (FixedDyadic n2)) : Prop :=
  forall y : R, models x1 y -> models x2 y.

Lemma refines_narrows {n1 n2 : nat} (x1 : Bounds (FixedDyadic n1)) (x2 : Bounds (FixedDyadic n2)) :
  (F.leb (lower x1) (upper x1) = true) -> refines x1 x2 -> 
    F.injR (upper x1) - F.injR (lower x1) <= F.injR (upper x2) - F.injR (lower x2).
Proof.
  unfold refines, models. destruct x1 as [l1 u1], x2 as [l2 u2]. simpl.
  intros Hinh H.
  apply F.leb_spec in Hinh.
  remember (F.injR l1) as l1'; remember (F.injR u1) as u1'.
  pose proof (H l1') as Hl.
  specialize (Hl (conj (Rle_refl l1') Hinh)).
  pose proof (H u1') as Hu.
  specialize (Hu (conj Hinh (Rle_refl u1'))).
  lra.
Qed.


Definition is_arbitrarily_accurate (xs : forall n, Bounds (FixedDyadic n)) :=
  forall n, refines (xs (S n)) (xs n) /\ 
    forall eps : R, 0 < eps -> exists n, F.injR (upper (xs n)) - F.injR (lower (xs n)) < eps.

Definition unique_limit (xs : forall n, Bounds (FixedDyadic n)) :=
  exists y : R, (forall n, models (xs n) y) /\ forall y', forall n, models (xs n) y' -> y = y'.
(*
Definition unique_limit (xs : forall n, Bounds (FixedDyadic n)) :=
  { y : R | (forall n, models (xs n) y) & forall y', forall n, models (xs n) y' -> y = y' }.
*)

Lemma arbitrarily_accurate_implies_unique_limit : forall (xs : forall n, Bounds (FixedDyadic n)),
  is_arbitrarily_accurate xs -> unique_limit xs.
Proof.
Admitted.

Lemma add_is_effective : forall (xs ys : forall n, Bounds (FixedDyadic n)),
  is_arbitrarily_accurate xs -> is_arbitrarily_accurate ys -> is_arbitrarily_accurate (fun n => add (xs n) (ys n)). 
Proof.
Admitted.

