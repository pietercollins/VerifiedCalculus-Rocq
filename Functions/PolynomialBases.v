(******************************************************************************
 *  Functions/PolynomialBases.v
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
Require Import RealAddenda.


Definition element {X : Type} (x : X) (A : Ensemble X) := Ensembles.In X A x.
Infix "∈" := element (at level 70, no associativity).


Inductive is_sorted_fst {I C : Type} {ltI : I -> I -> Prop} : list (I*C) -> Prop :=
   | is_sorted_fst_nil : is_sorted_fst nil
   | is_sorted_fst_one : forall x, is_sorted_fst (cons x nil)
   | is_sorted_fst_cons : forall x0 xs x1, head xs = Some x1 -> 
       ltI (fst x0) (fst x1) -> is_sorted_fst xs -> is_sorted_fst (cons x0 xs).
Arguments is_sorted_fst {I C} (ltI).

Lemma is_sorted_fst_cons_tail {I C} {ltI} : forall x (xs : list (I*C)), 
  is_sorted_fst ltI (cons x xs) -> is_sorted_fst ltI xs.
Proof.
 intros x xs Hx; inversion Hx; trivial; apply is_sorted_fst_nil.
Qed.

Lemma is_sorted_fst_cons_head {I C} {ltI} : forall x0 x1 (xs2 : list (I*C)), 
  is_sorted_fst ltI (x0 :: x1 :: xs2) -> ltI (fst x0) (fst x1).
Proof.
 intros x0 x1 xs2 Hxs. inversion Hxs. injection H1; intros H_; subst x1; assumption.
Qed.

Abbreviation isf := is_sorted_fst.

Module I.

Open Scope R_scope.

Class Basis (I : Type) := { 
  zero : I;
  ltb : I -> I -> bool;
  lt : I -> I -> Prop;
  le : I -> I -> Prop := fun i1 i2 => lt i1 i2 \/ eq i1 i2; 
  lt_irrefl : forall (i : I), lt i i -> False;
  lt_trans : forall (i1 i2 i3 : I), lt i1 i2 -> lt i2 i3 -> lt i1 i3;
  lt_eq_lt_dec : forall i1 i2, {lt i1 i2} + {eq i1 i2} + {lt i2 i1};
  ltb_lt_spec : forall i1 i2, ltb i1 i2 = true <-> lt i1 i2; 
  is_sorted_fst := fun {C : Type} => @isf I C lt;
  add : I -> I -> I;
  add_lt_mono_l : forall j1 j2 i, lt j1 j2 <-> lt (add i j1) (add i j2);
  X : Type;
  phi : I -> X -> R;
  phi_zero : forall x, phi zero x = 1;
  D : Ensemble X;
  unit_dom_inhabited : exists x, D x;
  unit_dom : forall (i : I) (x : X), (x ∈ D) -> (Rabs (phi i x) <= 1)%R;
  basis_add : forall (i1 i2 : I) (x : X), phi (add i1 i2) x = (phi i1 x) * (phi i2 x);
}.
Section IBasis_section.

Close Scope R_scope.


Context `{I : Type} `{BsI : Basis I}.

Lemma ltb_nlt_spec  : forall i1 i2 : I, ltb i1 i2 = false <-> ~(lt i1 i2).
Proof. intros i1 i2. split. 
  intros Hf Hlt. apply ltb_lt_spec in Hlt. rewrite -> Hlt in Hf. discriminate Hf.
  intro Hnlt. remember (ltb i1 i2) as b. apply eq_sym in Heqb. rewrite <- Heqb. destruct b. apply ltb_lt_spec in Heqb. contradiction. exact Heqb. 
Qed.
Lemma lt_asymm  : forall i1 i2 : I, lt i1 i2 -> ~ lt i2 i1.
Proof. intros i1 i2 H12 H21. apply (lt_irrefl i1). exact (lt_trans i1 i2 i1 H12 H21). Qed.
Lemma lt_le_incl  : forall i1 i2 : I, lt i1 i2 -> le i1 i2.
Proof. intros i1 i2 H. unfold le. left. exact H. Qed.
Lemma eq_le_incl : forall i1 i2, i1 = i2 -> le i1 i2.
Proof. intros i1 i2 H. unfold le. right. exact H. Qed.
Lemma lt_le_trans : forall i1 i2 i3, lt i1 i2 -> le i2 i3 -> lt i1 i3.
Proof. intros i1 i2 i3 H12 H23. destruct H23 as [H23|H23]. now apply (lt_trans _ i2). now rewrite <- H23. Qed.
Lemma le_trans : forall i1 i2 i3, le i1 i2 -> le i2 i3 -> le i1 i3.
Proof. intros i1 i2 i3 H12 H23. destruct H12 as [H12|H12]; destruct H23 as [H23|H23]. 
  left; now apply (lt_trans _ i2). left; now rewrite <- H23. left; now rewrite -> H12. right; now apply (eq_trans H12 H23). Qed.

End IBasis_section.



Declare Scope I_scope.
Delimit Scope I_scope with I.
Open Scope I_scope.
Infix "<" := lt.
Infix "<?" := ltb.
Infix "<=" := le.
Close Scope I_scope.

Bind Scope I_scope with Basis.

End I.

Abbreviation Basis := I.Basis.



Module Index.

Abbreviation add := N.add.

Lemma add_lt_mono_l : forall (a1 b2 c2 : N),
  N.lt b2 c2 -> N.lt (add a1 b2) (add a1 c2).
Proof.
  intros a b c Hbc.
  exact (proj1 (N.add_lt_mono_l _ _ _) Hbc).
Qed.

Definition uniomial (n : N) : R -> R := 
  fun x => RpowN x n.

Lemma uninomial_basis_add : forall (a b : N) (x : R),
  uniomial (add a b) x = (uniomial a x * uniomial b x)%R.
Proof.
  intros a b x.
  unfold uniomial.
  now rewrite <- RpowN_add.
Qed.

End Index.




Module MultiIndex.

Definition MultiIndex (n : nat) := Wrd n N.

Definition Missing (n : nat) (j : Ordinal n) (T : Type) :=
  { k : nat | k < n /\ k <> j } -> T.

Module MI.

Open Scope nat_scope.

Definition inject {T : Type} {n : nat} {j : Ordinal n} (w : Missing n j T) (v : T) : Wrd n T := 
  fun (k : Ordinal n) => match Nat.eq_dec j k with 
  | left _ => v
  | right Hjnek => w (exist _ _ (conj k.(val_lt _) (not_eq_sym Hjnek)))
  end.
Definition remove {T : Type} {n : nat} (w : Wrd n T) (j : Ordinal n) : Missing n j T :=
  fun k => w (ord (proj1_sig k) (proj1 (proj2_sig k))).

Lemma inject_remove {T n} : forall (w : Wrd n T) (j : Ordinal n), inject (remove w j) (w j) = w.
Proof.
  intros w j. apply wrd_eq. intro k.
  remember (Nat.eq_dec j k) as b.
  destruct b.
  - unfold inject. rewrite <- Heqb. apply wrd_at. exact  e.
  - unfold inject. rewrite <- Heqb. unfold remove. simpl. 
    apply wrd_at. reflexivity.
Qed.

Definition replace {T : Type} {n : nat} (w : Wrd n T) (j : Ordinal n) (v : T) : Wrd n T :=
  fun (k : Ordinal n) => match Nat.eq_dec j k with | left _ => v | right _ => w k end.
Lemma replace_at_eq {T n} : forall (w : Wrd n T) j v k, j = k -> (replace w j v) k = v. 
Proof. intros w j v k H. rewrite <- H. unfold replace. destruct (Nat.eq_dec j j) as [_|Hne]. reflexivity. contradiction. Qed.
Lemma replace_at_neq {T n} : forall (w : Wrd n T) j v k, j <> k -> (replace w j v) k = w k. 
Proof. intros w [j pj] v [k pk] H. unfold replace; simpl. destruct (Nat.eq_dec j k).
  exfalso; apply H; now apply ord_eq. reflexivity. Qed.
Lemma shift_replace_0 {T : Type} {n : nat} : forall (w : Wrd (S n) T) (p0 : O < S n) (v : T),
  shift (replace w (ord 0 p0) v) = shift w.
Proof. intros w p0 v. apply wrd_eq. intros [k pk]. unfold shift. now rewrite -> replace_at_neq. Qed.
Lemma shift_replace_succ {T : Type} {n : nat} : forall (w : Wrd (S n) T) (j : Ordinal n) (v : T),
  shift (replace w (ord_succ j) v) = replace (shift w) j v.
Proof. intros w [j pj] v. apply wrd_eq. intros [k pk]. unfold shift. destruct (Nat.eq_dec j k) as [H|H]. 
  repeat rewrite -> replace_at_eq. reflexivity. now apply ord_eq. unfold ord_succ; simpl. apply ord_eq; simpl. now rewrite -> H.
  repeat rewrite -> replace_at_neq. reflexivity. now apply ord_neq. 
  unfold ord_succ; simpl. intro Ho; apply H. apply eq_add_S. now apply (ord_eq_rev _ _ Ho). Qed.

Lemma replace_eq_inject_remove {T n} : forall (w : Wrd n T) (j : Ordinal n) (v : T), replace w j v = inject (remove w j) v.
Proof.
  intros w j v. apply wrd_eq. intro k.
  remember (Nat.eq_dec j k) as b.
  destruct b.
  - unfold inject, replace. now rewrite <- Heqb. 
  - unfold inject, remove, replace. rewrite <- Heqb. simpl. now apply wrd_at.
Qed.

Close Scope nat_scope.



Definition zero (n : nat) : MultiIndex n := fun _ => 0%N.

Definition add {n : nat} (a1 a2 : MultiIndex n) : MultiIndex n :=
  fun k => (a1 k + a2 k)%N.

Lemma add_comm {n : nat} : forall (a1 a2 : MultiIndex n), (add a1 a2) = (add a2 a1).
Proof. intros a1 a2. apply wrd_eq; intro k. apply N.add_comm. Qed.

Lemma add_shift {n : nat} : forall (a1 a2 : MultiIndex (S n)) (k : Ordinal n),
  (add (shift a1) (shift a2)) k = shift (add a1 a2) k.
Proof. trivial. Qed.

Lemma add_eqb_compat_at_l {n} (a1 a2 c : Wrd n N) :
  forall k, (a1 k =? a2 k)%N = ((add c a1) k =? (add c a2) k)%N.
Proof.
  unfold add. intro k. 
  remember (a1 k =? a2 k)%N as b eqn:Heq. apply eq_sym in Heq. 
  destruct b.
  - apply eq_sym. apply N.eqb_eq in Heq. apply N.eqb_eq. now rewrite -> Heq.
  - apply eq_sym. apply N.eqb_neq in Heq. apply N.eqb_neq. intro HeqS; apply Heq. 
    now apply N.add_cancel_l in HeqS.
Qed.

Lemma add_ltb_mono_at_l {n} (a1 a2 c : Wrd n N) :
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

Definition succ {n} (a : Wrd n N) (j : Ordinal n) := 
  replace a j (N.succ (a j)).

Definition unit {n} (j : Ordinal n) : MultiIndex n := 
  fun k => match Nat.eq_dec k j with 
  | left _ => 1%N
  | right _ => 0%N
  end.

Lemma succ_eq_add_unit {n} (a : Wrd n N) (j : Ordinal n) :
  succ a j = add a (unit j).
Proof.
  apply wrd_eq. intro k.
  destruct (Nat.eq_dec j k).
  - assert (j = k) as H. { now apply ord_eq. } 
    rewrite -> H.
    unfold succ; rewrite -> replace_at_eq by reflexivity.
    unfold add, unit. 
    replace (N.succ (a k)) with (a k + 1)%N by now apply N.add_1_r.
    destruct (Nat.eq_dec k k). reflexivity. contradiction.
  - unfold succ; rewrite -> replace_at_neq by now apply ord_neq.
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
Delimit Scope Lexicographic_scope with MI.
Bind Scope Lexicographic_scope with MultiIndex.

Open Scope Lexicographic_scope.
Infix "+" := MI.add.
Infix "<?" := lexicographic_ltb.
Infix "<" := lexicographic_lt.
Close Scope Lexicographic_scope.


Lemma lexicographic_ltb_succ {n : nat} : forall (a1 a2 : Wrd (S n) N),
  lexicographic_ltb a1 a2 = 
    let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      if (N.eqb (a1 i0) (a2 i0)) then lexicographic_ltb (shift a1) (shift a2) else (a1 i0 <? a2 i0)%N.
Proof. trivial. Qed.



Lemma lexicographic_ltb_zero {n : nat} : let i0 := ord 0 (Nat.lt_0_succ n) in
  forall a1 a2 : MultiIndex (S n), (a1 i0 <? a2 i0)%N = true -> (a1 <? a2) = true.
Proof.
  simpl; set (i0 := ord 0 (Nat.lt_0_succ n)).
  intros a1 a2 Hlt.
  assert (N.eqb (a1 i0) (a2 i0) = false) as Hneq. {
    apply N.eqb_neq. apply N.ltb_lt in Hlt. intro Heq. 
    rewrite -> Heq in Hlt. now apply N.lt_irrefl in Hlt. }
  rewrite -> Hneq. exact Hlt.
Qed.

Lemma lexicographic_ltb_eq_zero {n : nat} : let i0 := ord 0 (Nat.lt_0_succ n) in
  forall a1 a2 : MultiIndex (S n), (a1 i0 =? a2 i0)%N = true -> 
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
  forall (a1 a2 : MultiIndex (S n)), 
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
  forall (a1 a2 : MultiIndex (S n)), 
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
  - left; right. now apply wrd_0_eq.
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
       --- left; right. apply wrd_eq. intro j. destruct (Nat.eq_dec j i0).
           assert (j = i0) as H. { now apply ord_eq. } 
           rewrite -> H. exact H0.
           set (k := ord_pred j n0).
           assert (ord_succ k = j) as Hjk. { now apply ord_succ_pred. }
           rewrite <- Hjk. 
           assert (forall k, (shift a1) k = (shift a2) k) as Hsk. { now rewrite -> e. }
           rewrite <- shift_at. rewrite -> e. now rewrite -> shift_at.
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
  lexicographic_ltb b2 c2 = true -> lexicographic_ltb (MI.add a1 b2) (MI.add a1 c2) = true.
Proof.
  intro n.
  induction n.
  - simpl. tauto.
  - intros a b c Hbc.
    rewrite -> lexicographic_ltb_succ.
    simpl.
    set (i0 := ord 0 (Nat.lt_0_succ n)).
    assert ((MI.add a b i0 =? MI.add a c i0)%N = (b i0 =? c i0)%N) as H0. {
      apply Neqb_good. split. now apply Nplus_reg_l. intro H; unfold MI.add; simpl; f_equal; exact H. }
    rewrite -> H0.
    rewrite -> lexicographic_ltb_succ in Hbc.
    remember (b i0 =? c i0)%N as p. apply eq_sym in Heqp. 
    destruct p.
    -- (* Case b0 = c0 *) 
       simpl in Hbc, Heqp. unfold i0 in Heqp. rewrite -> Heqp in Hbc.
       apply IHn. exact Hbc.
    -- (* Case b0 <> c0 *) 
       simpl in Hbc, Heqp. unfold i0 in Heqp. rewrite -> Heqp in Hbc.
       unfold MI.add. rewrite -> N.ltb_lt. rewrite -> N.ltb_lt in Hbc. 
       now apply N.add_lt_mono_l. 
Qed.

Lemma lex_add_ltb_mono_l {n} (b1 b2 a : Wrd n N) :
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



Lemma lex_succ_ltb_mono {n} (a1 a2 : Wrd n N) (j : Ordinal n) :
  (a1 <? a2) = ((MI.succ a1 j) <? (MI.succ a2 j)).
Proof. 
  repeat rewrite -> MI.succ_eq_add_unit.
  rewrite -> (MI.add_comm a1), (MI.add_comm a2).
  now apply lex_add_ltb_mono_l.
Qed.

Lemma lex_succ_lt_mono {n} (a1 a2 : Wrd n N) (j : Ordinal n) :
  (a1 < a2) <-> ((MI.succ a1 j) < (MI.succ a2 j)).
Proof. 
  unfold lexicographic_lt.
  now rewrite -> (lex_succ_ltb_mono _ _ j).
Qed.




Open Scope R_scope.

Definition Vec (n : nat) (X : Type) := Wrd n X.

Fixpoint multinomial {n : nat} : (MultiIndex n) -> (Vec n R) -> R := 
  match n with
  | O => fun _ _ => 1
  | S n =>
      let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      fun a x => (RpowN (x i0) (a i0)) * @multinomial n (shift a) (shift x)
  end.

Lemma multinomial_succ {n : nat} (a : MultiIndex (S n)) (x : Vec (S n) R) : 
  multinomial a x = 
    let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      RpowN (x i0) (a i0) * multinomial (shift a) (shift x).
Proof. trivial. Qed.

Lemma multinomial_basis_add {n : nat} : forall (a b : MultiIndex n) (x : Vec n R),
  multinomial (MI.add a b) x = multinomial a x * multinomial b x.
Proof.
  induction n.
  - intros a b x. now rewrite -> Rmult_1_r.
  - intros a b x.
    repeat (rewrite -> multinomial_succ).
    set (i0 := ord 0 (Nat.lt_0_succ n)); simpl.
    replace (multinomial (shift (MI.add a b)) (shift x)) with (multinomial (MI.add (shift a) (shift b)) (shift x)) by f_equal.
    rewrite -> IHn.
    replace (RpowN (x i0) (MI.add a b i0)) with (RpowN (x i0) (a i0) * RpowN (x i0) (b i0)).
    -- ring.
    -- rewrite <- RpowN_add. reflexivity.
Qed.

Lemma multinomial_unit {n : nat} : forall (a : MultiIndex n) x, 
  (forall k, Rabs (x k) <= 1) -> (Rabs (multinomial a x) <= 1).
Proof.
  induction n.
  - intros a x Hx. unfold multinomial. rewrite -> Rabs_R1. exact (Rle_refl 1).
  - intros a x Hx. rewrite -> multinomial_succ.
    rewrite -> Rabs_mult.
    replace 1 with (1*1)%R by (now apply Rmult_1_l).
    apply Rmult_le_compat.
    -- now apply Rabs_pos.
    -- now apply Rabs_pos.
    -- apply Rabs_powN_le_1. now apply Hx.
    -- apply IHn. unfold shift. intro k. exact (Hx (ord_succ k)).
Qed.

Lemma multinomial_extensional {n : nat} : forall (a1 a2 : Wrd n N) (x1 x2 : Vec n R),
  (forall k, a1 k = a2 k) -> (forall k, x1 k = x2 k) -> multinomial a1 x1 = multinomial a2 x2.
Proof.
  induction n.
  - intros a1 a2 x1 x2 Ha Hx. unfold multinomial. reflexivity.
  - intros a1 a2 x1 x2 Ha Hx. rewrite -> multinomial_succ, -> multinomial_succ. simpl.
    f_equal. f_equal. now apply Hx. now apply Ha.
    apply IHn. unfold shift; intro k; now apply Ha. unfold shift; intro k; now apply Hx.
Qed.

Lemma multinomial_zero {n : nat } : forall (x : Vec n R), 
  multinomial (MI.zero n) x = 1.
Proof. intros x. induction n.
  - reflexivity.
  - rewrite -> multinomial_succ. specialize (IHn (shift x)). 
    rewrite <- (multinomial_extensional (shift (MI.zero (S n))) _ (shift x)) in IHn by reflexivity.
    rewrite -> IHn, Rmult_1_r. unfold MI.zero. now rewrite -> RpowN_zero.
Qed.

Lemma multinomial_0 {n : nat } : forall (a : MultiIndex n) (x : Vec n R) j, 
  (0 < a j)%N -> (x j = 0)%R -> (multinomial a x = 0)%R.
Proof.
  induction n.
  - intros a x j. destruct j as [j pj]. contradiction (Nat.nlt_0_r j pj).
  - intros a x j Ha Hx. rewrite -> multinomial_succ.
    destruct j as [j pj].
    destruct j. 
    -- set (i0 := ord 0 (Nat.lt_0_succ n)).
       assert (RpowN (x i0) (a i0) = 0). {  
         replace (x i0) with 0; [|rewrite <- Hx; now apply wrd_at_eq].
         apply RpowN_0.
         replace (a i0) with (a {| val := 0; val_lt := pj |}) by now apply wrd_at_eq.
         apply N.neq_0_lt_0. exact Ha. }
       simpl. rewrite -> H. now apply Rmult_0_l. 
    -- assert (multinomial (shift a) (shift x) = 0). {
         pose proof (proj2 (Nat.succ_lt_mono j n) pj) as qj.
         apply (IHn _ _ (ord j qj)).
         - unfold shift.
           replace (a (ord_succ (ord j qj))) with (a {| val := (S j); val_lt := pj |}) by now apply wrd_at_eq.
           exact Ha.
         - unfold shift. rewrite <- Hx. unfold ord_succ. now apply wrd_at_eq.
       }
       rewrite -> H. now apply Rmult_0_r.
Qed.


Definition multinomial_missing {n : nat} {j : Ordinal n}
  (a : Missing n j N) (x : Missing n j R) : R :=
    multinomial (MI.inject a 0%N) (MI.inject x 1%R).

Lemma multinomial_missing_extensional {n : nat} {j : Ordinal n} : 
  forall (a1 a2 : Missing n j N) (x1 x2 : Missing n j R),
    (forall k, a1 k = a2 k) -> (forall k, x1 k = x2 k) -> multinomial_missing a1 x1 = multinomial_missing a2 x2.
Proof.
  intros a1 a2 x1 x2 Ha Hx.
  unfold multinomial_missing.
  apply multinomial_extensional.
  - intro k. unfold MI.inject. remember (Nat.eq_dec j k) as b. destruct b. reflexivity. now apply Ha.
  - intro k. unfold MI.inject. remember (Nat.eq_dec j k) as b. destruct b. reflexivity. now apply Hx.
Qed.

Lemma multinomial_missing_remove {n : nat} (j : Ordinal n) : 
  forall (a : Wrd n N) (x : Wrd n R),
    multinomial_missing (MI.remove a j) (MI.remove x j) * RpowN (x j) (a j) = multinomial a x.
Proof.
  unfold multinomial_missing.
  induction n.
  - destruct j as [j pj]. contradiction (Nat.nlt_0_r j pj).
  - intros a x. rewrite -> multinomial_succ, multinomial_succ.
    simpl. destruct (Nat.eq_dec j 0) as [Hjeq0|Hjne0].
    -- set (i0 := ord 0 (Nat.lt_0_succ n)).
       assert (j = i0) as H. { now apply ord_eq. }
       rewrite -> H.
       repeat (rewrite <- MI.replace_eq_inject_remove).
       repeat rewrite -> MI.replace_at_eq by now apply ord_eq.
       repeat rewrite -> MI.shift_replace_0. rewrite -> RpowN_zero, Rmult_1_l.
       rewrite -> Rmult_comm; f_equal.
    -- repeat (rewrite <- MI.replace_eq_inject_remove).
       repeat rewrite -> MI.replace_at_eq by now apply ord_eq. 
       set (k := ord_pred j Hjne0).
       assert (j = ord_succ k) as HjSk. { apply eq_sym. now apply ord_succ_pred. }
       rewrite -> HjSk.
       repeat rewrite -> MI.shift_replace_succ.
       specialize (IHn k (shift a) (shift x)).
       repeat rewrite <- MI.replace_eq_inject_remove in IHn.
       rewrite <- IHn; clear IHn.
       now rewrite -> Rmult_assoc.
Qed.

End MultiIndex.



Module RBasis.

Export I.


Local Lemma Rle_abs_0_1 : (Rabs 0 <= 1)%R. 
Proof. rewrite -> Rabs_R0. exact Rle_0_1. Qed.


#[export]
Instance BsN : Basis N := {
  zero := N.of_nat O;
  ltb := N.ltb;
  lt := N.lt;
  lt_eq_lt_dec := N.lt_eq_lt_dec;
  ltb_lt_spec := N.ltb_lt_spec;
  lt_irrefl := N.lt_irrefl;
  lt_trans := N.lt_trans;
  add := N.add;
  add_lt_mono_l := N.add_lt_mono_l;
  X := R;
  phi := fun n x => RpowN x n;
  phi_zero := RpowN_zero;
  D := fun x => (Rabs x <= 1)%R;
  unit_dom_inhabited := ex_intro (fun x => (Rabs x <= 1)%R) 0 Rle_abs_0_1;
  unit_dom := fun x n => Rabs_powN_le_1 n x;
  basis_add := fun n1 n2 x => RpowN_add x n1 n2
}.

End RBasis.




Module RnBasis.

Import MultiIndex.

Definition Dn {n : nat} := fun (x : Vec n R) => forall k, Rabs (x k) <= 1.

Lemma Rn_unit_dom_inhabited {n : nat} : exists (x : Vec n R), (x ∈ Dn). 
Proof. exists (fun _ => 0). intro k. now rewrite -> Rabs_R0, Rle_0_1. Qed.

Lemma Rn_unit_dom {n : nat} : forall (a : MultiIndex n) (x : Vec n R), 
  (x ∈ Dn) -> (Rabs (multinomial a x) <= 1)%R. 
Proof. 
  induction n.
  - intros a x Hx. unfold multinomial. apply Req_le. exact Rabs_R1.
  - intros a x Hx. rewrite -> multinomial_succ.
    rewrite -> Rabs_mult.
    replace 1 with (1*1) by exact (Rmult_1_r 1).
    apply Rmult_le_compat.
    -- now apply Rabs_pos. 
    -- now apply Rabs_pos. 
    -- apply Rabs_powN_le_1. now apply Hx.
    -- apply IHn. unfold shift. intro k. now apply Hx.
Qed.

Lemma Rn_basis_add {n : nat} : forall (a1 a2 : MultiIndex n) (x : Vec n R), 
  multinomial (MI.add a1 a2) x = multinomial a1 x * multinomial a2 x.
Proof.
  induction n.
  - intros a1 a2 x. unfold multinomial. now rewrite -> Rmult_1_r.
  - intros a1 a2 x. rewrite -> multinomial_succ.
    simpl. set (i0 := ord 0 (Nat.lt_0_succ n)).
    replace (shift (MI.add a1 a2)) with (MI.add (shift a1) (shift a2)) by reflexivity.
    rewrite -> IHn.
    unfold MI.add.
    rewrite -> RpowN_add.
    lra.
Qed.

Section Rn_section.

Context `{n : nat}.

#[export]
Instance BsNn : Basis (MultiIndex n)  := {
  zero := fun k => 0%N;
  ltb := lexicographic_ltb;
  lt := lexicographic_lt;
  lt_eq_lt_dec := lex_lt_eq_lt_dec;
  ltb_lt_spec := lex_ltb_lt_spec;
  lt_irrefl := lex_lt_irrefl;
  lt_trans := lex_lt_trans;
  add := fun a1 a2 k => (a1 k + a2 k)%N;
  add_lt_mono_l := lex_add_lt_mono_l;
  X := Vec n R;
  phi := fun a x => multinomial a x;
  phi_zero := multinomial_zero;
  D := Dn;
  unit_dom_inhabited := Rn_unit_dom_inhabited;
  unit_dom := Rn_unit_dom;
  basis_add := Rn_basis_add;
}.

End Rn_section.

End RnBasis.