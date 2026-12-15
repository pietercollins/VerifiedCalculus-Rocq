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
Require Import Utilities.LexicographicOrder.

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

Definition MultiIndex (n : nat) := Word n N.

Module MI.

Open Scope nat_scope.



Definition zero (n : nat) : MultiIndex n := fun _ => 0%N.

Definition add {n : nat} (a1 a2 : MultiIndex n) : MultiIndex n :=
  fun k => (a1 k + a2 k)%N.

Lemma add_comm {n : nat} : forall (a1 a2 : MultiIndex n), (add a1 a2) = (add a2 a1).
Proof. intros a1 a2. apply Wrd.eq; intro k. apply N.add_comm. Qed.

Lemma add_shift {n : nat} : forall (a1 a2 : MultiIndex (S n)) (k : Ordinal n),
  (add (Wrd.shift a1) (Wrd.shift a2)) k = Wrd.shift (add a1 a2) k.
Proof. trivial. Qed.

Lemma add_eqb_compat_at_l {n} (a1 a2 c : Word n N) :
  forall k, (a1 k =? a2 k)%N = ((add c a1) k =? (add c a2) k)%N.
Proof.
  unfold add. intro k. 
  remember (a1 k =? a2 k)%N as b eqn:Heq. apply eq_sym in Heq. 
  destruct b.
  - apply eq_sym. apply N.eqb_eq in Heq. apply N.eqb_eq. now rewrite -> Heq.
  - apply eq_sym. apply N.eqb_neq in Heq. apply N.eqb_neq. intro HeqS; apply Heq. 
    now apply N.add_cancel_l in HeqS.
Qed.

Lemma add_ltb_mono_at_l {n} (a1 a2 c : Word n N) :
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

Definition succ {n} (a : Word n N) (j : Ordinal n) := 
  Wrd.replace a j (N.succ (a j)).

Definition unit {n} (j : Ordinal n) : MultiIndex n := 
  fun k => match Nat.eq_dec k j with 
  | left _ => 1%N
  | right _ => 0%N
  end.

Lemma succ_eq_add_unit {n} (a : Word n N) (j : Ordinal n) :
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


Open Scope R_scope.

Definition Vec (n : nat) (X : Type) := Word n X.

Fixpoint multinomial {n : nat} : (MultiIndex n) -> (Vec n R) -> R := 
  match n with
  | O => fun _ _ => 1
  | S n =>
      let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      fun a x => (RpowN (x i0) (a i0)) * @multinomial n (Wrd.shift a) (Wrd.shift x)
  end.

Lemma multinomial_succ {n : nat} (a : MultiIndex (S n)) (x : Vec (S n) R) : 
  multinomial a x = 
    let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      RpowN (x i0) (a i0) * multinomial (Wrd.shift a) (Wrd.shift x).
Proof. trivial. Qed.

Lemma multinomial_basis_add {n : nat} : forall (a b : MultiIndex n) (x : Vec n R),
  multinomial (MI.add a b) x = multinomial a x * multinomial b x.
Proof.
  induction n.
  - intros a b x. now rewrite -> Rmult_1_r.
  - intros a b x.
    repeat (rewrite -> multinomial_succ).
    set (i0 := ord 0 (Nat.lt_0_succ n)); simpl.
    replace (multinomial (Wrd.shift (MI.add a b)) (Wrd.shift x)) with (multinomial (MI.add (Wrd.shift a) (Wrd.shift b)) (Wrd.shift x)) by f_equal.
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
    -- apply IHn. unfold Wrd.shift. intro k. exact (Hx (Ord.succ k)).
Qed.

Lemma multinomial_extensional {n : nat} : forall (a1 a2 : Word n N) (x1 x2 : Vec n R),
  (forall k, a1 k = a2 k) -> (forall k, x1 k = x2 k) -> multinomial a1 x1 = multinomial a2 x2.
Proof.
  induction n.
  - intros a1 a2 x1 x2 Ha Hx. unfold multinomial. reflexivity.
  - intros a1 a2 x1 x2 Ha Hx. rewrite -> multinomial_succ, -> multinomial_succ. simpl.
    f_equal. f_equal. now apply Hx. now apply Ha.
    apply IHn. unfold Wrd.shift; intro k; now apply Ha. unfold Wrd.shift; intro k; now apply Hx.
Qed.

Lemma multinomial_zero {n : nat } : forall (x : Vec n R), 
  multinomial (MI.zero n) x = 1.
Proof. intros x. induction n.
  - reflexivity.
  - rewrite -> multinomial_succ. specialize (IHn (Wrd.shift x)). 
    rewrite <- (multinomial_extensional (Wrd.shift (MI.zero (S n))) _ (Wrd.shift x)) in IHn by reflexivity.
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
         replace (x i0) with 0; [|rewrite <- Hx; now apply Wrd.at_eq].
         apply RpowN_0.
         replace (a i0) with (a {| val := 0; val_lt := pj |}) by now apply Wrd.at_eq.
         apply N.neq_0_lt_0. exact Ha. }
       simpl. rewrite -> H. now apply Rmult_0_l. 
    -- assert (multinomial (Wrd.shift a) (Wrd.shift x) = 0). {
         pose proof (proj2 (Nat.succ_lt_mono j n) pj) as qj.
         apply (IHn _ _ (ord j qj)).
         - unfold Wrd.shift.
           replace (a (Ord.succ (ord j qj))) with (a {| val := (S j); val_lt := pj |}) by now apply Wrd.at_eq.
           exact Ha.
         - unfold Wrd.shift. rewrite <- Hx. unfold Ord.succ. now apply Wrd.at_eq.
       }
       rewrite -> H. now apply Rmult_0_r.
Qed.


Definition multinomial_missing {n : nat} {j : Ordinal n}
  (a : Wrd.Missing n j N) (x : Wrd.Missing n j R) : R :=
    multinomial (Wrd.inject a 0%N) (Wrd.inject x 1%R).

Lemma multinomial_missing_extensional {n : nat} {j : Ordinal n} : 
  forall (a1 a2 : Wrd.Missing n j N) (x1 x2 : Wrd.Missing n j R),
    (forall k, a1 k = a2 k) -> (forall k, x1 k = x2 k) -> multinomial_missing a1 x1 = multinomial_missing a2 x2.
Proof.
  intros a1 a2 x1 x2 Ha Hx.
  unfold multinomial_missing.
  apply multinomial_extensional.
  - intro k. unfold Wrd.inject. remember (Nat.eq_dec j k) as b. destruct b. reflexivity. now apply Ha.
  - intro k. unfold Wrd.inject. remember (Nat.eq_dec j k) as b. destruct b. reflexivity. now apply Hx.
Qed.

Lemma multinomial_missing_remove {n : nat} (j : Ordinal n) : 
  forall (a : Word n N) (x : Word n R),
    multinomial_missing (Wrd.remove a j) (Wrd.remove x j) * RpowN (x j) (a j) = multinomial a x.
Proof.
  unfold multinomial_missing.
  induction n.
  - destruct j as [j pj]. contradiction (Nat.nlt_0_r j pj).
  - intros a x. rewrite -> multinomial_succ, multinomial_succ.
    simpl. destruct (Nat.eq_dec j 0) as [Hjeq0|Hjne0].
    -- set (i0 := ord 0 (Nat.lt_0_succ n)).
       assert (j = i0) as H. { now apply Ord.eq. }
       rewrite -> H.
       repeat (rewrite -> Wrd.inject_remove_replace).
       repeat rewrite -> Wrd.replace_at_eq by now apply Ord.eq.
       repeat rewrite -> Wrd.shift_replace_zero. rewrite -> RpowN_zero, Rmult_1_l.
       rewrite -> Rmult_comm; f_equal.
    -- set (i0 := ord 0 (Nat.lt_0_succ n)).
       assert (j <> i0) as H. { now apply Ord.neq. }
       repeat (rewrite -> Wrd.inject_remove_replace).
       repeat rewrite -> Wrd.replace_at_neq by exact H.
       set (k := Ord.pred j Hjne0).
       assert (j = Ord.succ k) as HjSk. { 
         apply eq_sym. now apply Ord.succ_pred. }
       rewrite -> HjSk.
       repeat rewrite -> Wrd.shift_replace_succ.
       specialize (IHn k (Wrd.shift a) (Wrd.shift x)).
       repeat rewrite -> Wrd.inject_remove_replace in IHn.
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
    -- apply IHn. unfold Wrd.shift. intro k. now apply Hx.
Qed.

Lemma Rn_basis_add {n : nat} : forall (a1 a2 : MultiIndex n) (x : Vec n R), 
  multinomial (MI.add a1 a2) x = multinomial a1 x * multinomial a2 x.
Proof.
  induction n.
  - intros a1 a2 x. unfold multinomial. now rewrite -> Rmult_1_r.
  - intros a1 a2 x. rewrite -> multinomial_succ.
    simpl. set (i0 := ord 0 (Nat.lt_0_succ n)).
    replace (Wrd.shift (MI.add a1 a2)) with (MI.add (Wrd.shift a1) (Wrd.shift a2)) by reflexivity.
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