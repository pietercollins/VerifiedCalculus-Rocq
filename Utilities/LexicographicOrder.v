(******************************************************************************
 *  Functions/LexicographicOrder.v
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

From Stdlib Require Import List.
From Stdlib Require Import Ensembles.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import NArith.
From Stdlib Require Import Reals.
From Stdlib Require Import Lra.

Require Import Utilities.Words.

Require Import IntAddenda.


Open Scope N_scope.


Import Words.Wrd(shift).

Definition MultiIndex (n : nat) := Word n N.

Module MI.

Definition zero (n : nat) : MultiIndex n := fun _ => 0%N.

Definition add {n : nat} (a1 a2 : MultiIndex n) : MultiIndex n :=
  fun k => (a1 k + a2 k).

Lemma add_comm {n : nat} : forall (a1 a2 : MultiIndex n), (add a1 a2) = (add a2 a1).
Proof. intros a1 a2. apply Wrd.eq; intro k. apply N.add_comm. Qed.

Lemma add_shift {n : nat} : forall (a1 a2 : MultiIndex (S n)) (k : Ordinal n),
  (add (shift a1) (shift a2)) k = shift (add a1 a2) k.
Proof. trivial. Qed.

Lemma add_eqb_compat_at_l {n} (a1 a2 c : MultiIndex n) :
  forall k, (a1 k =? a2 k)%N = ((add c a1) k =? (add c a2) k)%N.
Proof.
  unfold add. intro k. 
  remember (a1 k =? a2 k)%N as b eqn:Heq. apply eq_sym in Heq. 
  destruct b.
  - apply eq_sym. apply N.eqb_eq in Heq. apply N.eqb_eq. now rewrite -> Heq.
  - apply eq_sym. apply N.eqb_neq in Heq. apply N.eqb_neq. intro HeqS; apply Heq. 
    now apply N.add_cancel_l in HeqS.
Qed.

Lemma add_ltb_mono_at_l {n} (a1 a2 c : MultiIndex n) :
  forall k, (a1 k <? a2 k)%N = ((add c a1) k <? (add c a2) k)%N.
Proof.
  unfold add. intro k. 
  remember (a1 k <? a2 k)%N as b eqn:Hlt. apply eq_sym in Hlt. 
  destruct b.
  - apply eq_sym. rewrite -> N.ltb_lt in *.
    now apply N.add_lt_mono_l.
  - apply eq_sym; rewrite -> N.ltb_nlt in *.
    intro HltS; apply Hlt. 
    now apply N.add_lt_mono_l in HltS.
Qed.

Definition succ {n} (a : MultiIndex n) (j : Ordinal n) := 
  Wrd.replace a j (N.succ (a j)).

Definition unit {n} (j : Ordinal n) : MultiIndex n := 
  fun k => match Nat.eq_dec k j with 
  | left _ => 1%N
  | right _ => 0%N
  end.

Lemma succ_eq_add_unit {n} (a : MultiIndex n) (j : Ordinal n) :
  succ a j = add a (unit j).
Proof.
  apply Wrd.eq. intro k.
  destruct (Nat.eq_dec j k).
  - assert (j = k) as H. { now apply Ord.eq. } 
    rewrite -> H.
    unfold succ; rewrite -> Wrd.replace_at_eq by reflexivity.
    unfold add, unit. 
    replace (N.succ (a k)) with (a k + 1)%N by now apply N.add_1_r.
    destruct (Nat.eq_dec k k). reflexivity. contradiction.
  - unfold succ; rewrite -> Wrd.replace_at_neq by now apply Ord.neq.
    unfold add, unit. 
    destruct (Nat.eq_dec k j). 
    apply eq_sym in e; contradiction. apply eq_sym; now apply N.add_0_r.
Qed.

End MI.


Fixpoint lexicographic_ltb {n : nat} : MultiIndex n ->  MultiIndex n -> bool :=
  match n with
  | O => fun _ _ => false
  | S n =>
      let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
        fun a1 a2 => if (N.eqb (a1 i0) (a2 i0)) then @lexicographic_ltb n (shift a1) (shift a2) else (a1 i0 <? a2 i0)%N
  end.

Definition lexicographic_lt {n : nat} (a1 a2 : MultiIndex n) := lexicographic_ltb a1 a2 = true.

Declare Scope Lexicographic_scope.
Delimit Scope Lexicographic_scope with Lex.
Bind Scope Lexicographic_scope with Word.

Infix "+" := MI.add : Lexicographic_scope.
Infix "<?" := lexicographic_ltb : Lexicographic_scope.
Infix "<" := lexicographic_lt : Lexicographic_scope.


Open Scope Lexicographic_scope.

Import MI(add,succ).

Lemma lexicographic_ltb_succ {n : nat} : forall (a1 a2 : Word (S n) N),
  lexicographic_ltb a1 a2 = 
    let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      if (N.eqb (a1 i0) (a2 i0)) then lexicographic_ltb (shift a1) (shift a2) else (a1 i0 <? a2 i0)%N.
Proof. trivial. Qed.



Lemma lexicographic_ltb_zero {n : nat} : let i0 := ord 0 (Nat.lt_0_succ n) in
  forall a1 a2 : Word (S n) N, (a1 i0 <? a2 i0)%N = true -> (a1 <? a2) = true.
Proof.
  simpl; set (i0 := ord 0 (Nat.lt_0_succ n)).
  intros a1 a2 Hlt.
  assert (N.eqb (a1 i0) (a2 i0) = false) as Hneq. {
    apply N.eqb_neq. apply N.ltb_lt in Hlt. intro Heq. 
    rewrite -> Heq in Hlt. now apply N.lt_irrefl in Hlt. }
  rewrite -> Hneq. exact Hlt.
Qed.

Lemma lexicographic_ltb_eq_zero {n : nat} : let i0 := ord 0 (Nat.lt_0_succ n) in
  forall a1 a2 : Word (S n) N, (a1 i0 =? a2 i0)%N = true -> 
    (a1 <? a2) = ((shift a1) <? (shift a2)).
Proof.
  simpl; set (i0 := ord 0 (Nat.lt_0_succ n)).
  intros a1 a2 Heq.
  now rewrite -> Heq. 
Qed.

Lemma lex_ltb_lt_spec {n} : forall (a1 a2 : MultiIndex n), 
  (lexicographic_ltb a1 a2 = true) <-> (lexicographic_lt a1 a2).
Proof. intros a1 a2; reflexivity. Qed.

Local Lemma lex_ltb_spec {n} : 
  forall (a1 a2 : Word (S n) N), 
    (lexicographic_ltb a1 a2) = let i0 := ord 0 (Nat.lt_0_succ n) in 
      (orb (a1 i0 <? a2 i0)%N (andb (a1 i0 =? a2 i0)%N (lexicographic_ltb (shift a1) (shift a2)))).
Proof.
  intros a1 a2.
  rewrite -> lexicographic_ltb_succ.
  simpl. set (i0 := ord 0 (Nat.lt_0_succ n)).
  remember (a1 i0 =? a2 i0)%N as beq eqn:Hbeq; apply eq_sym in Hbeq.
  remember (a1 i0 <? a2 i0)%N as blt eqn:Hblt; apply eq_sym in Hblt.
  remember (shift a1 <? shift a2) as bs.
  destruct beq.
  - destruct blt.
    -- rewrite -> N.eqb_eq in Hbeq. rewrite -> N.ltb_lt in Hblt.
       rewrite -> Hbeq in Hblt. contradiction (N.lt_irrefl _ Hblt). 
    -- tauto.
  - rewrite -> Bool.andb_false_l, Bool.orb_false_r. tauto.
Qed.

Local Lemma lex_lt_spec {n} : 
  forall (a1 a2 : Word (S n) N), 
    lexicographic_lt a1 a2 <-> let i0 := ord 0 (Nat.lt_0_succ n) in 
      (a1 i0 < a2 i0)%N \/ ( (a1 i0 = a2 i0) /\ lexicographic_lt (shift a1) (shift a2) ).
Proof.
  intros a1 a2.
  unfold lexicographic_lt.
  rewrite -> lex_ltb_spec.
  simpl. set (i0 := ord 0 (Nat.lt_0_succ n)).
  rewrite <- N.ltb_lt.
  rewrite <- N.eqb_eq.
  remember (a1 i0 <? a2 i0)%N as blt0.
  remember (a1 i0 =? a2 i0)%N as beq0.
  remember (shift a1 <? shift a2) as bs.
  apply ( @iff_trans _ (blt0 = true \/ (beq0 && bs)%bool = true) _).
  - now apply Bool.orb_true_iff.
  - apply or_iff_compat_l.
    now apply Bool.andb_true_iff.
Qed.


Lemma lex_lt_eq_lt_dec {n} : forall (a1 a2 : MultiIndex n), {lexicographic_lt a1 a2} + {a1=a2} + {lexicographic_lt a2 a1}.
Proof.
  induction n.
  - left; right. now apply Wrd.eq_0.
  - intros a1 a2.
    set (i0 := ord 0 (Nat.lt_0_succ n)).
    remember (a1 i0 <? a2 i0)%N as b12 eqn:Hb12; apply eq_sym in Hb12.
    remember (a2 i0 <? a1 i0)%N as b21 eqn:Hb21; apply eq_sym in Hb21.
    destruct b12. 2: destruct b21.
    -- left; left. apply lexicographic_ltb_zero. exact Hb12.
    -- right. apply lexicographic_ltb_zero. exact Hb21.
    -- assert ((a1 i0 =? a2 i0) = true)%N as H0. {
         apply N.ltb_nlt in Hb12, Hb21.
         destruct (N.lt_eq_lt_dec (a1 i0) (a2 i0)). destruct s.
         contradiction. now apply N.eqb_eq. contradiction.  }
       apply N.eqb_eq in H0.
       destruct (IHn (shift a1) (shift a2)). destruct s.
       --- left; left. rewrite -> lex_lt_spec; simpl. right. split. exact H0. exact l.
       --- left; right. apply Wrd.eq. intro j. destruct (Nat.eq_dec j i0).
           assert (j = i0) as H. { now apply Ord.eq. } 
           rewrite -> H. exact H0.
           set (k := Ord.pred j n0).
           assert (Ord.succ k = j) as Hjk. { now apply Ord.succ_pred. }
           rewrite <- Hjk. 
           assert (forall k, (shift a1) k = (shift a2) k) as Hsk. { now rewrite -> e. }
           rewrite <- Wrd.shift_at. rewrite -> e. now rewrite -> Wrd.shift_at.
        --- right. rewrite -> lex_lt_spec; simpl. right. split. exact (eq_sym H0). exact l.
Qed.



Lemma lex_lt_irrefl {n} : forall (a : MultiIndex n),
  ~ (lexicographic_lt a a).
Proof.
  induction n.
  - intros a. unfold lexicographic_lt. apply Bool.not_true_iff_false.
    now unfold lexicographic_ltb.
  - intros a Ha.  
    apply lex_lt_spec in Ha.
    destruct Ha as [Hlt0|[Heq0 Hs]].
    -- exact (N.lt_irrefl _ Hlt0).
    -- exact (IHn (shift a) Hs).
Qed.

Lemma lex_lt_trans {n} : forall (a1 a2 a3 : MultiIndex n),
  (lexicographic_lt a1 a2) -> (lexicographic_lt a2 a3) -> (lexicographic_lt a1 a3).
Proof. 
  induction n.
  - intros a1 a2 a3 H12 H23. unfold lexicographic_lt. 
    now unfold lexicographic_ltb.
  - intros a1 a2 a3 H12 H23.
    apply lex_lt_spec.
    apply lex_lt_spec in H12, H23.
    remember (ord 0 (Nat.lt_0_succ n)) as i0.
    destruct H12 as [H12lt|[H12eq H12S]];
    destruct H23 as [H23lt|[H23eq H23S]].
    -- left. now apply (N.lt_trans _ (a2 i0) _).   
    -- left. rewrite <- H23eq. exact H12lt.
    -- left. rewrite -> H12eq. exact H23lt.
    -- right. split. 
       --- exact (eq_trans H12eq H23eq).
       --- now apply (IHn _ (shift a2) _).
Qed.


Local Lemma Neqb_good : forall (a1 a2 b1 b2 : N), (a1 =? a2)%N = (b1 =? b2)%N <-> (a1=a2 <-> b1=b2).
Proof.
  intros a1 a2 b1 b2.
  remember ((a1 =? a2)%N) as pa; apply eq_sym in Heqpa.
  remember ((b1 =? b2)%N) as pb; apply eq_sym in Heqpb.
  destruct pa; destruct pb.
  - repeat rewrite -> N.eqb_eq in *. tauto.
  - rewrite -> N.eqb_eq, -> N.eqb_neq in *. split. intro Hf; discriminate Hf. tauto.
  - rewrite -> N.eqb_eq, -> N.eqb_neq in *. split. intro Hf; discriminate Hf. tauto.
  - rewrite -> N.eqb_neq in *. tauto.
Qed.

Lemma add_lexicographic_ltb_mono_l : forall {n : nat} (a1 b2 c2 : MultiIndex n),
  lexicographic_ltb b2 c2 = true -> lexicographic_ltb (a1 + b2) (a1 + c2) = true.
Proof.
  intro n.
  induction n.
  - simpl. tauto.
  - intros a b c Hbc.
    rewrite -> lexicographic_ltb_succ.
    simpl.
    set (i0 := ord 0 (Nat.lt_0_succ n)).
    assert ((((a + b)%Lex i0) =? (a + c)%Lex i0) = (b i0 =? c i0)) as H0. {
      apply Neqb_good. split. now apply Nplus_reg_l. intro H; unfold add; simpl; f_equal; exact H. }
    rewrite -> H0.
    rewrite -> lexicographic_ltb_succ in Hbc.
    remember (b i0 =? c i0)%N as p. apply eq_sym in Heqp. 
    destruct p.
    -- (* Case b0 = c0 *) 
       simpl in Hbc, Heqp. unfold i0 in Heqp. rewrite -> Heqp in Hbc.
       apply IHn. exact Hbc.
    -- (* Case b0 <> c0 *) 
       simpl in Hbc, Heqp. unfold i0 in Heqp. rewrite -> Heqp in Hbc.
       unfold add. rewrite -> N.ltb_lt. rewrite -> N.ltb_lt in Hbc. 
       now apply N.add_lt_mono_l. 
Qed.

Lemma lex_add_ltb_mono_l {n} (b1 b2 a : MultiIndex n) :
  (b1 <? b2) = (a + b1 <? a + b2).
Proof. 
  induction n.
  - reflexivity.
  - rewrite -> lexicographic_ltb_succ; simpl.
    set (i0 := ord 0 (Nat.lt_0_succ n)).
    remember (N.eqb (b1 i0) (b2 i0)) as beq eqn:Hbeq; apply eq_sym in Hbeq.
    remember (N.ltb (b1 i0) (b2 i0)) as blt.
    destruct beq. 2: destruct blt.
    -- rewrite <- MI.add_eqb_compat_at_l. rewrite -> Hbeq.
       now apply IHn.
    -- rewrite <- MI.add_eqb_compat_at_l. rewrite -> Hbeq.
       rewrite <- MI.add_ltb_mono_at_l. exact Heqblt.
   -- rewrite <- MI.add_eqb_compat_at_l. rewrite -> Hbeq.
      rewrite <- MI.add_ltb_mono_at_l. exact Heqblt.
Qed.

Lemma lex_add_lt_mono_l {n} (b1 b2 a : MultiIndex n) :
  (b1 < b2) <-> (a + b1 < a + b2).
Proof. 
  unfold lexicographic_lt.
  now rewrite -> (lex_add_ltb_mono_l b1 b2 a).
Qed.



Lemma lex_succ_ltb_mono {n} (a1 a2 : MultiIndex n) (j : Ordinal n) :
  (a1 <? a2) = ((succ a1 j) <? (succ a2 j)).
Proof. 
  repeat rewrite -> MI.succ_eq_add_unit.
  rewrite -> (MI.add_comm a1), (MI.add_comm a2).
  now apply lex_add_ltb_mono_l.
Qed.

Lemma lex_succ_lt_mono {n} (a1 a2 : MultiIndex n) (j : Ordinal n) :
  (a1 < a2) <-> ((MI.succ a1 j) < (MI.succ a2 j)).
Proof. 
  unfold lexicographic_lt.
  now rewrite -> (lex_succ_ltb_mono _ _ j).
Qed.

Close Scope Lexicographic_scope.
Close Scope N_scope.
