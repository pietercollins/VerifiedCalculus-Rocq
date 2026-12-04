(******************************************************************************
 *  Numbers/CRealAddenda.v
 *
 *  Copyright 2026 Pieter Collins, Robert Szczelina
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


From Stdlib Require Import QArith.
From Stdlib Require Export ConstructiveCauchyReals.
From Stdlib Require Import Lqa.
From Stdlib Require Import Lia.

Open Scope Q_scope.

Local Lemma CReal_lt_q_helper : forall (a b : Q) (p : Z),
  (2 * 2 ^ p < b - a)%Q -> (a + 2 ^ p < (b + a) * (1 # 2))%Q.
Proof.
  intros a b p. lra.
Qed.

Local Lemma CReal_q_lt_helper : forall (a b : Q) (p : Z), 
 (2 * 2 ^ p < b - a)%Q -> (- b + 2 ^ p < - ((b + a) * (1 # 2)))%Q.
Proof. intros a b p. lra. Qed.

Close Scope Q_scope.


Open Scope CReal_scope.

Definition myCRealQ_between {a b : CReal} (H : a < b) : Q :=
  let z := proj1_sig H in
    (((seq b z) + (seq a z)) * (1#2))%Q.

Lemma CReal_lt_opp_reg : forall a b : CReal, -b < -a -> a < b.
Proof. 
  intros a b H.
  apply (CReal_plus_lt_reg_l (-b)).
  apply (CReal_plus_lt_reg_r (-a)).
  rewrite CReal_plus_opp_l.
  rewrite -> CReal_plus_0_l.
  rewrite CReal_plus_assoc.
  rewrite CReal_plus_opp_r.
  rewrite -> CReal_plus_0_r.
  exact H.
Qed.


Lemma myCRealQ_between_correct {a b : CReal} (H : a < b) :
  a < inject_Q (myCRealQ_between H) < b.
Proof.
  unfold myCRealQ_between.
  pose proof (proj2_sig H) as Habp; simpl in Habp.
  remember (proj1_sig H) as p eqn:Hp.
  remember ((((seq b p) + (seq a p)) * (1#2))%Q) as q eqn:Hq.
  split.
  - apply (CReal_le_lt_trans _ _ _ (inject_Q_compare a p)). 
    apply inject_Q_lt.
    rewrite -> Hq. 
    now apply (CReal_lt_q_helper _ _ _ Habp).
  - apply CReal_lt_opp_reg.
    apply (CReal_le_lt_trans _ _ _ (inject_Q_compare (-b) p)). 
    rewrite <- opp_inject_Q.
    apply inject_Q_lt.
    rewrite -> Hq. 
    unfold CReal_opp, CReal_opp_seq; simpl.
    now apply (CReal_q_lt_helper _ _ _ Habp).
Qed.

Definition CRealQ_dense' (a b : CReal) (H : (a < b)%CReal)
     : { q : Q  &  a < inject_Q q < b } := 
  existT _ (myCRealQ_between H) (myCRealQ_between_correct H).


(*

Example a := inject_Q (11#7)%Q.
Example b := inject_Q (15#8)%Q.

Lemma altb : (a < b)%CReal.
Proof. apply inject_Q_lt. unfold Qlt, a, b. simpl. lia. Qed.

Compute (myCRealQ_between altb).

*)

Close Scope CReal_scope.
