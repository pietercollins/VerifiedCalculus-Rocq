(******************************************************************************
 *  Functions/PolynomialModelsAntiderivative.v
 *
 *  Copyright 2010 Milad Niqui
 *            2023-26 Pieter Collins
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

Require Import Utilities.Words.
Require Import Numbers.Calculus.
Require Import Numbers.Analysis.

Require Export PolynomialModels.
Require Export PolynomialModelMonomialScale.
Require Export PolynomialModelUnivariateAntiderivative.


From Stdlib Require Import Recdef.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lra.

Require Import IntAddenda.

Open Scope R_scope.

Section PolynomialModelMultivariateAntiderivative.

Import MultiIndex.

Lemma multinomial_cons : forall {n} (a : Wrd (S n) N) (x : Vec (S n) R),
  let i := ord 0 (Nat.lt_0_succ n) in 
    multinomial a x = RpowN (x i) (a i) * multinomial (shft a) (shft x).
Proof. intros; trivial. Qed.

Lemma multinomial_extensional {n : nat} : forall (a1 a2 : Wrd n N) (x1 x2 : Vec n R),
  (forall k, a1 k = a2 k) -> (forall k, x1 k = x2 k) -> multinomial a1 x1 = multinomial a2 x2.
Proof.
  induction n.
  - intros a1 a2 x1 x2 Ha Hx. unfold multinomial. reflexivity.
  - intros a1 a2 x1 x2 Ha Hx. rewrite -> multinomial_cons, -> multinomial_cons.
    f_equal. f_equal. now apply Hx. now apply Ha.
    apply IHn. unfold shft; intro k; now apply Ha. unfold shft; intro k; now apply Hx.
Qed.

Lemma pow_multinomial_0 {n : nat } : forall (a : MultiIndex n) (x : Vec n R) j, (0 < a j)%N -> (x j = 0)%R -> (multinomial a x = 0)%R.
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
         exact Ha. }
       simpl. rewrite -> H. now apply Rmult_0_l. 
    -- assert (multinomial (shft a) (shft x) = 0). {
         pose proof (proj2 (Nat.succ_lt_mono j n) pj) as qj.
         apply (IHn _ _ (ord j qj)).
         - unfold shft.
           replace (a (ord_succ (ord j qj))) with (a {| val := (S j); val_lt := pj |}) by now apply wrd_at_eq.
           exact Ha.
         - unfold shft. rewrite <- Hx. unfold ord_succ. now apply wrd_at_eq.
       }
       rewrite -> H. now apply Rmult_0_r.
Qed.


Open Scope nat_scope.

Definition Missing (n : nat) (j : Ordinal n) (T : Type) :=
  { k : nat | k < n /\ k <> j } -> T.

Definition inject {T : Type} {n : nat} {j : Ordinal n} (w : Missing n j T) (v : T) : Wrd n T := 
  fun (k : Ordinal n) => match Nat.eq_dec j k with 
  | left _ => v
  | right Hjnek => w (exist _ _ (conj k.(val_lt _) (not_eq_sym Hjnek)))
  end.

Definition remove {T : Type} {n : nat} (w : Wrd n T) (j : Ordinal n) : Missing n j T :=
  fun k => w (ord (proj1_sig k) (proj1 (proj2_sig k))).

Lemma ord_eq_rev {n} : forall j k : Ordinal n, j = k -> j.(val _) = k.(val _).
Proof. intros j k Hjk. now rewrite -> Hjk. Qed.
Lemma ord_neq {n} : forall j k : Ordinal n, j.(val _) <> k.(val _) -> j <> k.
Proof. intros j k Hojk Hjk; apply Hojk; now apply ord_eq_rev. Qed.

Definition replace {T : Type} {n : nat} (w : Wrd n T) (j : Ordinal n) (v : T) : Wrd n T :=
  fun (k : Ordinal n) => match Nat.eq_dec j k with | left _ => v | right _ => w k end.
Lemma replace_at_eq {T n} : forall (w : Wrd n T) j v k, j = k -> (replace w j v) k = v. 
Proof. intros w j v k H. rewrite <- H. unfold replace. destruct (Nat.eq_dec j j) as [_|Hne]. reflexivity. contradiction. Qed.
Lemma replace_at_neq {T n} : forall (w : Wrd n T) j v k, j <> k -> (replace w j v) k = w k. 
Proof. intros w [j pj] v [k pk] H. unfold replace; simpl. destruct (Nat.eq_dec j k).
  exfalso; apply H; now apply ord_eq. reflexivity. Qed.
Lemma shift_replace_0 {T : Type} {n : nat} : forall (w : Wrd (S n) T) (p0 : O < S n) (v : T),
  shft (replace w (ord 0 p0) v) = shft w.
Proof. intros w p0 v. apply wrd_eq. intros [k pk]. unfold shft. now rewrite -> replace_at_neq. Qed.
Lemma shift_replace_succ {T : Type} {n : nat} : forall (w : Wrd (S n) T) (j : Ordinal n) (v : T),
  shft (replace w (ord_succ j) v) = replace (shft w) j v.
Proof. intros w [j pj] v. apply wrd_eq. intros [k pk]. unfold shft. destruct (Nat.eq_dec j k) as [H|H]. 
  repeat rewrite -> replace_at_eq. reflexivity. now apply ord_eq. unfold ord_succ; simpl. apply ord_eq. now rewrite -> H.
  repeat rewrite -> replace_at_neq. reflexivity. now apply ord_neq. 
  unfold ord_succ; simpl. intro Ho; apply H. apply eq_add_S. now apply (ord_eq_rev _ _ Ho). Qed.



Lemma inject_remove {T n} : forall (w : Wrd n T) (j : Ordinal n), inject (remove w j) (w j) = w.
Proof.
  intros w j. apply wrd_eq. intro k.
  remember (Nat.eq_dec j k) as b.
  destruct b.
  - unfold inject. rewrite <- Heqb. apply wrd_at. exact  e.
  - unfold inject. rewrite <- Heqb. unfold remove. simpl. 
    apply wrd_at. reflexivity.
Qed.

Lemma replace_eq_inject_remove {T n} : forall (w : Wrd n T) (j : Ordinal n) (v : T), replace w j v = inject (remove w j) v.
Proof.
  intros w j v. apply wrd_eq. intro k.
  remember (Nat.eq_dec j k) as b.
  destruct b.
  - unfold inject, replace. now rewrite <- Heqb. 
  - unfold inject, remove, replace. rewrite <- Heqb. simpl. now apply wrd_at.
Qed.

Close Scope nat_scope.

Definition multinomial_missing {n : nat} {j : Ordinal n} (a : Missing n j N) (x : Missing n j R) : R :=
  multinomial (inject a 0%N) (inject x 1).

Lemma multinomial_missing_extensional {n : nat} : forall (j : Ordinal n) (a1 a2 : Missing n j N) (x1 x2 : Missing n j R),
  (forall k, a1 k = a2 k) -> (forall k, x1 k = x2 k) -> multinomial_missing a1 x1 = multinomial_missing a2 x2.
Proof.
  intros j a1 a2 x1 x2 Ha Hx.
  unfold multinomial_missing.
  apply multinomial_extensional.
  - intro k. unfold inject. remember (Nat.eq_dec j k) as b. destruct b. reflexivity. now apply Ha.
  - intro k. unfold inject. remember (Nat.eq_dec j k) as b. destruct b. reflexivity. now apply Hx.
Qed.

Lemma multinomial_missing_remove {n : nat} (j : Ordinal n) : 
  forall (a : Wrd n N) (x : Wrd n R),
    multinomial_missing (remove a j) (remove x j) * RpowN (x j) (a j) = multinomial a x.
Proof.
  unfold multinomial_missing.
  induction n.
  - destruct j as [j pj]. contradiction (Nat.nlt_0_r j pj).
  - destruct j as [j pj]. intros a x. rewrite -> multinomial_succ, multinomial_succ.
    simpl. destruct (Nat.eq_dec j 0) as [Hjeq0|Hjne0].
    -- revert pj. rewrite -> Hjeq0. intro pj.
       repeat (rewrite <- replace_eq_inject_remove).
       repeat rewrite -> replace_at_eq by now apply ord_eq.
       repeat rewrite -> shift_replace_0. unfold RpowN. rewrite -> Rpow_zero, Rmult_1_l.
       rewrite -> Rmult_comm; f_equal. f_equal. now apply wrd_at_eq. f_equal; now apply wrd_at_eq.
    -- repeat (rewrite <- replace_eq_inject_remove).
       repeat rewrite -> replace_at_eq by now apply ord_eq. 
       set (k := pred j).
       assert (j = S k) as HjSk. { apply Nat.neq_0_lt_0 in Hjne0 as H0ltj. unfold k. now rewrite -> Nat.succ_pred_pos. }
       assert (k < n)%nat as pk. { apply Nat.succ_lt_mono. rewrite <- HjSk; exact pj. }
       assert ((ord j pj) = ord_succ (ord k pk)) as Hojk. { apply ord_eq. exact HjSk. }
       unfold ord in Hojk. rewrite -> Hojk.
       repeat rewrite -> shift_replace_succ.
       specialize (IHn (ord k pk) (shft a) (shft x)).
       repeat rewrite <- replace_eq_inject_remove in IHn.
       rewrite <- IHn; clear IHn.
       now rewrite -> Rmult_assoc.
Qed.

Definition MIsucc {n} (a : Wrd n N) (j : Ordinal n) := 
  replace a j (N.succ (a j)).

Lemma MI_succ_eqb_inj_at {n} (a1 a2 : Wrd n N) (j : Ordinal n) :
  forall k, (a1 k =? a2 k)%N = ((MIsucc a1 j k) =? (MIsucc a2 j k))%N.
Proof.
  unfold MIsucc. intro k. 
  destruct (Nat.eq_dec j k).
  - assert (j = k) as H. { now apply ordinal_eq. } 
    rewrite -> H.
    repeat rewrite -> replace_at_eq by reflexivity.
    remember (a1 k =? a2 k)%N as b. apply eq_sym in Heqb. 
    destruct b.
    -- apply eq_sym. apply N.eqb_eq in Heqb. apply N.eqb_eq. now rewrite -> Heqb.
    -- apply eq_sym. apply N.eqb_neq in Heqb. apply N.eqb_neq. intro HeqSb; apply Heqb. now apply N.succ_inj.
 - repeat rewrite -> replace_at_neq by now apply ord_neq. reflexivity.
Qed.

Lemma MI_succ_ltb_mono_at {n} (a1 a2 : Wrd n N) (j : Ordinal n) :
  forall k, (a1 k <? a2 k)%N = ((MIsucc a1 j k) <? (MIsucc a2 j k))%N.
Proof.
  unfold MIsucc. intro k. 
  remember (a1 k <? a2 k)%N as b. apply eq_sym in Heqb. 
  destruct (Nat.eq_dec j k).
  - assert (j = k) as H. { now apply ordinal_eq. } 
    rewrite -> H.
    repeat rewrite -> replace_at_eq by reflexivity.
    destruct b.
    -- apply eq_sym. rewrite -> N.ltb_lt in *.
       now apply N.succ_lt_mono in Heqb.
    -- apply eq_sym; rewrite -> N.ltb_nlt in *.
       intro Hlt; apply Heqb. 
       now apply N.succ_lt_mono.
  - repeat rewrite -> replace_at_neq by now apply ord_neq.
    symmetry. exact Heqb.
Qed.



Lemma Nat_lt_succ_pred_lt : forall m n, (m < S n -> m <> 0 -> pred m < n)%nat.
Proof. intros m n HmSn Hm0. destruct m as [|m]. contradiction. 
  rewrite -> Nat.pred_succ. now apply Nat.succ_lt_mono. Qed.

Definition ord_pred {n} (j : Ordinal (S n)) (H : (j.(val _) <> 0)%nat) : Ordinal n :=
  ord _ (Nat_lt_succ_pred_lt j n j.(val_lt _) H).
Lemma ord_succ_pred {n} (j : Ordinal (S n)) (H : (j.(val _) <> 0)%nat) :
  ord_succ (ord_pred j H) = j.
Proof.
  unfold ord_succ, ord_pred. destruct j as [j pj]. apply ord_eq. simpl.
  destruct j. contradiction. now rewrite -> Nat.pred_succ.
Qed.

Lemma MIsucc_ltb_mono {n} (a1 a2 : Wrd n N) (j : Ordinal n) :
  (a1 <? a2) = ((MIsucc a1 j) <? (MIsucc a2 j)).
Proof. 
  induction n.
  - reflexivity.
  - rewrite -> lexicographic_ltb_succ; simpl.
    set (i0 := ord 0 (Nat.lt_0_succ n)).
    remember (N.eqb (a1 i0) (a2 i0)) as beq eqn:Hbeq; apply eq_sym in Hbeq.
    remember (N.ltb (a1 i0) (a2 i0)) as blt.
    destruct beq. 2: destruct blt.
    -- rewrite <- (MI_succ_eqb_inj_at _ _ j). rewrite -> Hbeq.
       destruct (Nat.eq_dec j i0).
       --- assert (j = i0) as H. { now apply ordinal_eq. } 
           rewrite -> H. 
           unfold MIsucc, i0. repeat rewrite -> shift_replace_0.
           reflexivity.
       --- set (k := ord_pred j n0).
           replace j with (ord_succ k) by now apply ord_succ_pred.
           specialize (IHn (shft a1) (shft a2) k).
           rewrite -> IHn.
           assert (forall a, MIsucc (shft a) k = shft (MIsucc a (ord_succ k))). {
             intro a. unfold MIsucc. rewrite -> shift_replace_succ. reflexivity.
           }
           now repeat rewrite -> H.  
   -- rewrite <- (MI_succ_eqb_inj_at _ _ j). rewrite -> Hbeq.
      rewrite <- (MI_succ_ltb_mono_at _ _ j). exact Heqblt.
   -- rewrite <- (MI_succ_eqb_inj_at _ _ j). rewrite -> Hbeq.
      rewrite <- (MI_succ_ltb_mono_at _ _ j). exact Heqblt.
Qed.

Lemma MIsucc_lt_mono {n} (a1 a2 : Wrd n N) (j : Ordinal n) :
  (a1 < a2) <-> ((MIsucc a1 j) < (MIsucc a2 j)).
Proof. 
  unfold lexicographic_lt.
  now rewrite -> (MIsucc_ltb_mono _ _ j).
Qed.

Definition element {X : Type} (x : X) (A : Ensemble X) := Ensembles.In X A x.
Infix "∈" := element (at level 70, no associativity).

Local Lemma lexicographic_ltb_zero {n : nat} : let i0 := ord 0 (Nat.lt_0_succ n) in
  forall a1 a2 : MultiIndex (S n), (a1 i0 <? a2 i0)%N = true -> (a1 <? a2 = true).
Proof.
  simpl; set (i0 := ord 0 (Nat.lt_0_succ n)).
  intros a1 a2 Hlt.
  assert (N.eqb (a1 i0) (a2 i0) = false) as Hneq. {
    apply N.eqb_neq. apply N.ltb_lt in Hlt. intro Heq. 
    rewrite -> Heq in Hlt. now apply N.lt_irrefl in Hlt. }
  rewrite -> Hneq. exact Hlt.
Qed.

Local Lemma lexicographic_ltb_eq_zero {n : nat} : let i0 := ord 0 (Nat.lt_0_succ n) in
  forall a1 a2 : MultiIndex (S n), (a1 i0 =? a2 i0)%N = true -> (a1 <? a2) = ((shft a1) <? (shft a2)).
Proof.
  simpl; set (i0 := ord 0 (Nat.lt_0_succ n)).
  intros a1 a2 Heq.
  now rewrite -> Heq. 
Qed.

Local Lemma lex_ltb_lt_spec {n} : forall (a1 a2 : MultiIndex n), 
  (lexicographic_ltb a1 a2 = true) <-> (lexicographic_lt a1 a2).
Proof. intros a1 a2; reflexivity. Qed.

Local Lemma lex_ltb_spec {n} : 
  forall (a1 a2 : MultiIndex (S n)), 
    (lexicographic_ltb a1 a2) = let i0 := ord 0 (Nat.lt_0_succ n) in 
      (orb (a1 i0 <? a2 i0)%N (andb (a1 i0 =? a2 i0)%N (lexicographic_ltb (shft a1) (shft a2)))).
Proof.
  intros a1 a2.
  rewrite -> lexicographic_ltb_succ.
  simpl. set (i0 := ord 0 (Nat.lt_0_succ n)).
  remember (a1 i0 =? a2 i0)%N as beq eqn:Hbeq; apply eq_sym in Hbeq.
  remember (a1 i0 <? a2 i0)%N as blt eqn:Hblt; apply eq_sym in Hblt.
  remember (shft a1 <? shft a2) as bs.
  destruct beq.
  - destruct blt.
    -- rewrite -> N.eqb_eq in Hbeq. rewrite -> N.ltb_lt in Hblt.
       rewrite -> Hbeq in Hblt. contradiction (N.lt_irrefl _ Hblt). 
    -- tauto.
  - rewrite -> Bool.andb_false_l, Bool.orb_false_r. tauto.
Qed.

Local Lemma lex_lt_spec {n} : 
  forall (a1 a2 : MultiIndex (S n)), 
      lexicographic_lt a1 a2 <-> let i0 := ord 0 (Nat.lt_0_succ n) in (a1 i0 < a2 i0)%N \/ ( (a1 i0 = a2 i0) /\ lexicographic_lt (shft a1) (shft a2) ).
Proof.
  intros a1 a2.
  unfold lexicographic_lt.
  rewrite -> lex_ltb_spec.
  simpl. set (i0 := ord 0 (Nat.lt_0_succ n)).
  rewrite <- N.ltb_lt.
  rewrite <- N.eqb_eq.
  remember (a1 i0 <? a2 i0)%N as blt0.
  remember (a1 i0 =? a2 i0)%N as beq0.
  remember (shft a1 <? shft a2) as bs.
  apply ( @iff_trans _ (blt0 = true \/ (beq0 && bs)%bool = true) _).
  - now apply Bool.orb_true_iff.
  - apply or_iff_compat_l.
    now apply Bool.andb_true_iff.
Qed.


Local Lemma lex_lt_eq_lt_dec {n} : forall (a1 a2 : MultiIndex n), {lexicographic_lt a1 a2} + {a1=a2} + {lexicographic_lt a2 a1}.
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
         destruct (Nlt_eq_lt_dec (a1 i0) (a2 i0)). destruct s.
         contradiction. now apply N.eqb_eq. contradiction.  }
       apply N.eqb_eq in H0.
       destruct (IHn (shft a1) (shft a2)). destruct s.
       --- left; left. rewrite -> lex_lt_spec; simpl. right. split. exact H0. exact l.
       --- left; right. apply wrd_eq. intro j. destruct (Nat.eq_dec j i0).
           assert (j = i0) as H. { now apply ordinal_eq. } 
           rewrite -> H. exact H0.
           set (k := ord_pred j n0).
           assert (ord_succ k = j) as Hjk. { now apply ord_succ_pred. }
           rewrite <- Hjk. 
           assert (forall k, (shft a1) k = (shft a2) k) as Hsk. { now rewrite -> e. }
           rewrite <- shft_at. rewrite -> e. now rewrite -> shft_at.
        --- right. rewrite -> lex_lt_spec; simpl. right. split. exact (eq_sym H0). exact l.
Qed.



Local Lemma lex_lt_irrefl {n} : forall (a : MultiIndex n),
  ~ (lexicographic_lt a a).
Proof.
  induction n.
  - intros a. unfold lexicographic_lt. apply Bool.not_true_iff_false.
    now unfold lexicographic_ltb.
  - intros a Ha.  
    apply lex_lt_spec in Ha.
    destruct Ha as [Hlt0|[Heq0 Hs]].
    -- exact (N.lt_irrefl _ Hlt0).
    -- exact (IHn (shft a) Hs).
Qed.

Local Lemma lex_lt_trans {n} : forall (a1 a2 a3 : MultiIndex n),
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
       --- now apply (IHn _ (shft a2) _).
Qed.

Local Lemma lex_add_lt_mono_l {n : nat} : forall (a1 a2 a3 : MultiIndex n),
  (lexicographic_lt a1 a2) <-> (lexicographic_lt (a3+a1) (a3+a2)).
Proof. Admitted.

Definition Dn {n : nat} := fun (x : Vec n R) => forall k, Rabs (x k) <= 1.

Lemma Rn_unit_dom {n : nat} : forall (a : MultiIndex n) (x : Vec n R), (x ∈ Dn) -> (Rabs (multinomial a x) <= 1)%R. 
Proof. 
  induction n.
  - intros a x Hx. unfold multinomial. apply Req_le. exact Rabs_R1.
  - intros a x Hx. rewrite -> multinomial_succ.
    rewrite -> Rabs_mult.
    replace 1 with (1*1) by exact (Rmult_1_r 1).
    apply Rmult_le_compat.
    -- now apply Rabs_pos. 
    -- now apply Rabs_pos. 
    -- apply RpowN_abs_le_1. now apply Hx.
    -- apply IHn. unfold shft. intro k. now apply Hx.
Qed.

Lemma Rn_basis_add {n : nat} : forall (a1 a2 : MultiIndex n) (x : Vec n R), multinomial (add a1 a2) x = multinomial a1 x * multinomial a2 x.
Proof.
  induction n.
  - intros a1 a2 x. unfold multinomial. now rewrite -> Rmult_1_r.
  - intros a1 a2 x. rewrite -> multinomial_succ.
    simpl. set (i0 := ord 0 (Nat.lt_0_succ n)).
    replace (shft (a1 + a2)) with ((shft a1) + (shft a2)) by reflexivity.
    rewrite -> IHn.
    unfold add.
    rewrite -> RpowN_add.
    lra.
Qed.


Context `{n : nat}.


#[export]
Instance BsNn : Basis (MultiIndex n)  := {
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
  D := Dn;
  unit_dom := Rn_unit_dom;
  basis_add := Rn_basis_add;
}.


Context `{F : Type} `{FltF : Float F}.

Definition I := MultiIndex n.
Definition X := Vec n R.

Definition D (x : X) := forall k, Rabs (x k) <= 1.
Definition phi := @multinomial n.
Definition RnPolynomial := list (I * R).
Abbreviation Rn := X.


Open Scope I_scope.
Infix "<?" := lexicographic_ltb.
Infix "<" := lexicographic_lt.
Infix "+" := add.
Close Scope I_scope.
Delimit Scope I_scope with I.

Fixpoint RnPeval (p : RnPolynomial) (x : Rn) : R :=
  match p with
  | nil => 0
  | t0 :: p1 => (snd t0) * phi (fst t0) x + RnPeval p1 x 
  end.

Lemma RnPeval_cons : forall t0 (p1 : RnPolynomial) x, 
  RnPeval (t0::p1) x = ((snd t0) * phi (fst t0) x + RnPeval p1 x)%R.
Proof. reflexivity. Qed.
Lemma RnPeval_cons_pair : forall a c (p : RnPolynomial) x, 
  RnPeval ((a,c)::p) x = (c * phi a x + RnPeval p x)%R.
Proof. reflexivity. Qed.

Definition MIunit {n} (j : Ordinal n) : MultiIndex n := 
  fun k => match Nat.eq_dec k j with 
  | left _ => 1%N
  | right _ => 0%N
  end.

Fixpoint RnPantiderivative (p : RnPolynomial) (j : Ordinal n) : RnPolynomial :=
  match p with
  | nil => nil
  | (a,c) :: p' => ( MIsucc a j, Rdiv c (NtoR (N.succ (a j))) ) :: RnPantiderivative p' j
  end.

Lemma RnPantiderivative_cons : forall t (p : RnPolynomial) j, 
  RnPantiderivative (t::p) j = ( MIsucc (fst t) j , Rdiv (snd t) (NtoR (N.succ ((fst t) j))) ) :: RnPantiderivative p j.
Proof. destruct t; reflexivity. Qed.
Lemma RnPantiderivative_cons_pair : forall a c (p : RnPolynomial) j, 
  RnPantiderivative ((a,c)::p) j = ( MIsucc a j , Rdiv c (NtoR (N.succ (a j))) ) :: RnPantiderivative p j.
Proof. reflexivity. Qed.

Lemma RnPantiderivative_0' : forall (p : RnPolynomial) (j : Ordinal n) (x : Missing n j R), 
  RnPeval (RnPantiderivative p j) (inject x 0) = 0.
Proof.
  intros p; induction p.
  - reflexivity.
  - intros j x.
    destruct a as (a,c).
    rewrite -> RnPantiderivative_cons_pair, RnPeval_cons. simpl.
    rewrite -> IHp, -> Rplus_0_r. 
    replace (phi (MIsucc a j) (inject x 0)) with 0.
    now rewrite -> Rmult_0_r.
    apply eq_sym. 
    apply (pow_multinomial_0 _ _ j).
    -- unfold add. replace ((MIsucc a j) j) with (N.succ (a j))%N. lia.
       unfold MIsucc. destruct (Nat.eq_dec j j) as [_|H]. rewrite -> replace_at_eq; reflexivity. exfalso; apply H; trivial.
    -- unfold inject. destruct (Nat.eq_dec j j) as [_|H]. reflexivity. exfalso; apply H; trivial.
Qed.

Lemma RnPantiderivative_0 : forall (p : RnPolynomial) (j : Ordinal n) (x : Wrd n R), 
  (x j = 0) -> RnPeval (RnPantiderivative p j) x = 0.
Proof.
  intros p; induction p.
  - reflexivity.
  - intros j x Hx.
    destruct a as (a,c).
    rewrite -> RnPantiderivative_cons_pair, RnPeval_cons. simpl.
    rewrite -> (IHp j x Hx), -> Rplus_0_r. 
    replace (phi (MIsucc a j) x) with 0.
    now rewrite -> Rmult_0_r.
    apply eq_sym. 
    apply (pow_multinomial_0 _ _ j).
    -- unfold add. replace ((MIsucc a j) j) with (N.succ (a j))%N. lia.
       unfold MIsucc. destruct (Nat.eq_dec j j) as [_|H]. rewrite -> replace_at_eq; reflexivity. exfalso; apply H; trivial.
    -- exact Hx.
Qed.

(*
Definition unit_vector {n} (j : Ordinal n) : Vec n R := 
  fun k => match Nat.eq_dec k j with 
  | left _ => 1%R
  | right _ => 0%R
  end.
Definition vvadd {n} (v1 v2 : Vec n R) : Vec n R := fun k => ((v1 k) + (v2 k))%R.
Definition svmul {n} (s : R) (v : Vec n R) : Vec n R := fun k => (s * (v k))%R.
Local Abbreviation e := unit_vector.
Theorem RnPantiderivative_term_correct : forall (a : I) (j : Ordinal n) (x : Vec n R),
  derivable_pt_lim (fun t => multinomial a (vvadd x (svmul t (e j)))) 0 (multinomial (a + MIunit j) x / NtoR (N.succ (a j))).
Proof.
Admitted.
*)

Definition partial_derivable_pt_lim {n : nat} (If : Vec n R -> R) (j : Ordinal n) (x : Vec n R) (l : R) := 
  derivable_pt_lim (fun t => If (replace x j t)) (x j) l.

Definition is_antiderivative_at (If f : Rn -> R) (j : Ordinal n) (x : Wrd n R) :=
  derivable_pt_lim (fun t => If (replace x j t)) (x j) (f x) .

Definition is_antiderivative (If f : Rn -> R) (j : Ordinal n) :=
  forall (x : Wrd n R), derivable_pt_lim (fun t => If (replace x j t)) (x j) (f x) .

Theorem RnPantiderivative_correct : forall (p : RnPolynomial) (j : Ordinal n),
  is_antiderivative (RnPeval (RnPantiderivative p j)) (RnPeval p) j.
Proof.
  unfold is_antiderivative.
  intros p j x.
  induction p.
  - simpl. now apply derivable_pt_lim_const.
  - destruct a as (a,c). rewrite -> RnPantiderivative_cons_pair.
    rewrite -> RnPeval_cons.
    apply ( derivable_pt_lim_ext (plus_fct (fun t => c * (phi (MIsucc a j) (replace x j t) / NtoR (N.succ (a j))))
              (fun t => RnPeval (RnPantiderivative p j) (replace x j t))) ). {
      intro w; rewrite -> RnPeval_cons_pair. unfold plus_fct. lra. }
    apply derivable_pt_lim_plus.
    -- simpl.
       apply derivable_pt_lim_scal.
       replace (phi a x) with
         (multinomial_missing (remove a j) (remove x j) * (NtoR (N.succ (a j)) * (RpowN (x j) (a j))) / (NtoR (N.succ (a j)))).
       apply ( derivable_pt_lim_ext (fun t => multinomial_missing (remove a j) (remove x j) * (RpowN t (N.succ (a j)) / NtoR (N.succ (a j)))) ). {
         intro t. rewrite <- (multinomial_missing_remove j). rewrite -> Rmult_div_assoc. f_equal. f_equal.
         - destruct j as [j pj].
           unfold remove, MIsucc.
           apply multinomial_missing_extensional. 
           -- intros [k [pk pjk]]. simpl in pjk. remember (Nat.eq_dec j k) as b. destruct b. 
              contradiction (pjk (eq_sym e)).
              simpl. rewrite -> replace_at_neq. reflexivity. now apply ord_neq.
           -- intros [k [pk pjk]]. simpl in pjk. remember (Nat.eq_dec j k) as b. destruct b. 
              contradiction (pjk (eq_sym e)).
              unfold replace. simpl. rewrite <- Heqb. reflexivity.
         - f_equal. now rewrite -> replace_at_eq. unfold MIsucc; destruct (Nat.eq_dec j j). 
           now rewrite -> replace_at_eq. rewrite -> replace_at_eq; reflexivity.
       }
       rewrite <- Rmult_div_assoc.
       apply derivable_pt_lim_scal.
       rewrite -> Rmult_comm, <- Rmult_div_assoc. rewrite -> Rdiv_diag, Rmult_1_r.
       now apply derivable_pt_lim_powN_div.
       exact (NtoR_succ (a j)).
       {
         rewrite <- (multinomial_missing_remove j).
         rewrite <- Rmult_div_assoc.
         f_equal. rewrite -> Rmult_comm, <- Rmult_div_assoc, -> Rdiv_diag, Rmult_1_r. reflexivity. now apply NtoR_succ.
        }
    -- exact IHp.
Qed.


Fixpoint FnPantiderivative (p : Polynomial BsNn FltF) (j : Ordinal n) : Polynomial BsNn FltF :=
  match p with
  | nil => nil
  | (a0,c0) :: p1 => ( MIsucc a0 j , F.div near c0 (F.of_N (N.succ (a0 j))) ) :: FnPantiderivative p1 j
  end.

Lemma FnPantiderivative_nil : forall (j : Ordinal n), FnPantiderivative nil j = nil.
Proof. reflexivity. Qed.

Lemma FnPantiderivative_cons : forall t p j, 
  FnPantiderivative (t::p) j = ( MIsucc (fst t) j , F.div_near (snd t) (F.of_N (N.succ ((fst t) j))) ) :: FnPantiderivative p j.
Proof. destruct t. reflexivity. Qed.

Lemma Pantiderivative_cons_pair : forall a c p j, 
  FnPantiderivative ((a,c)::p) j = ( MIsucc a j , F.div_near c (F.of_N (N.succ (a j))) ) :: FnPantiderivative p j.
Proof. reflexivity. Qed.

Lemma is_sorted_fst_cons_cons : forall (a0:I*F) a1 p2, I.is_sorted_fst (a0::a1::p2) -> (fst a0 < fst a1)%I.
Proof. 
  intros a0 a1 p2 Hs.
  remember (a0::a1::p2) as p.
  destruct Hs.
  - discriminate Heqp.
  - discriminate Heqp.
  - rename H0 into H01. injection Heqp. intros Hxs H0.
    rewrite -> Hxs in H. simpl in H. injection H; intro H1.
    rewrite <- H0, -> H1. 
    replace (fst x0 <? fst x1) with (I.ltb (fst x0) (fst x1)). 2: { reflexivity. } 
    exact H01.
Qed.

Lemma Pantiderivative_sorted : forall p j, I.is_sorted_fst p -> I.is_sorted_fst (FnPantiderivative p j).
Proof.
  induction p as [|(a0,c0) [|(a1,c1) p2]].
    (* nil *)
  - intros j H0; trivial.
    (* a :: nil *)
  - intros j H1. rewrite -> FnPantiderivative_cons. constructor 2.
    (* a :: p *)
  - intros j H2.
    assert ((a0 < a1)%I) as Ha01. {
      now apply (is_sorted_fst_cons_cons (a0,c0) (a1,c1) p2). }
    assert (H_ap:I.is_sorted_fst ((a1,c1) :: p2)). {
      apply is_sorted_fst_cons_inv with (a0,c0). exact H2. }
    rewrite FnPantiderivative_cons.
    remember (MIsucc a0 j , F.div near c0 (F.of_N (N.succ (a0 j)))) as b0.
    remember (MIsucc a1 j, F.div near c1 (F.of_N (N.succ (a1 j)))) as b1.
    assert (hd_error (FnPantiderivative ((a1,c1)::p2) j) = Some b1) as Hhd. {
      unfold hd_error. rewrite -> Heqb1, FnPantiderivative_cons. reflexivity. }
    assert ((fst b0 < fst b1)%I) as Hb01. {
      replace (fst b0) with (MIsucc a0 j) by now rewrite -> Heqb0.
      replace (fst b1) with (MIsucc a1 j) by now rewrite -> Heqb1.
      apply (proj1 (MIsucc_lt_mono a0 a1 j)). exact Ha01.
    }
    simpl.
    pose proof (is_sorted_fst_cons b0 (FnPantiderivative ((a1,c1)::p2) j) b1 Hhd Hb01 (IHp j H_ap)) as H.
    rewrite -> Heqb0 in H.
    exact H. 
Qed.

Definition div_err_up x1 x2 := F.div2_up (F.sub_up (F.div_up x1 x2) (F.div_down x1 x2)).

Lemma div_err_up_correct : forall x1 x2, (F.injR x2 <> 0) ->
  Rdist (F.injR (F.div_near x1 x2)) (F.injR x1 / F.injR x2) <= F.injR (div_err_up x1 x2).
Proof. 
  intros x1 x2 Hx2.
  unfold div_err_up.
  set (rd := F.div_down x1 x2); 
  set (rn := F.div_near x1 x2);
  set (ru := F.div_up x1 x2).
  set (y1 := F.injR x1); set (y2 := F.injR x2).
  assert (Rdist (F.injR rn) (y1/y2) <= Rdist (F.injR ru) (y1/y2)) as Hnu. {
    apply F.div_near_spec. exact Hx2. }
  assert (Rdist (F.injR rn) (y1/y2) <= Rdist (F.injR rd) (y1/y2)) as Hnd. {
    apply F.div_near_spec. exact Hx2. }
  assert (y1/y2 <= F.injR (F.div_up x1 x2)) as Hu. {
    apply Rge_le; apply F.div_up_spec. exact Hx2. }
  assert (F.injR (F.div_down x1 x2) <= y1/y2) as Hd. {
    apply F.div_down_spec. exact Hx2. }
  transitivity ( (Rdist (F.injR ru) (y1/y2) + Rdist (F.injR rd) (y1/y2)) / 2).
    lra.
    transitivity ( (F.injR (F.sub_up ru rd)) / 2 ).
    rewrite -> Rdiv_def. apply Rmult_le_compat_r.
      apply Rlt_le. apply Rinv_pos. exact Rlt_0_2.
    unfold Rdist.
    rewrite -> Rabs_pos_eq.
    rewrite -> Rabs_neg_eq.
    stepl (F.injR ru - F.injR rd).
    apply Rge_le. now apply F.sub_up_spec.
    lra.
    now apply Rle_minus.
    now apply Rle_Rminus_zero.
    apply Rge_le. unfold F.div2_up, F.div2. 
    replace (2%R) with (F.injR (F.of_nat 2)).
    apply F.div_up_spec.
    rewrite -> F.ninjr_spec. exact (not_O_S_INR 1). 
    now rewrite -> F.ninjr_spec. 
Qed.

Definition FnPantiderivative_error : Polynomial BsNn FltF -> Ordinal n -> F :=
  fun p j => (fold_right ( fun t => F.add_up (div_err_up (snd t) (F.of_N (N.succ ((fst t) j)))) ) F.null p) .

Lemma FnPantiderivative_error_cons : forall a c (p : Polynomial BsNn FltF) j, 
  FnPantiderivative_error ((a,c)::p) j = F.add_up (div_err_up c (F.of_N (N.succ (a j)))) (FnPantiderivative_error p j).
Proof. reflexivity. Qed.


Fixpoint FnPinjRnP (p : Polynomial BsNn FltF) : list (MultiIndex n * R) :=
  match p with
  | nil => nil
  | t::p => (fst t, F.injR (snd t)) :: (FnPinjRnP p)
  end.

Lemma PinjR_cons: forall a (p : Polynomial BsNn FltF), FnPinjRnP (a::p) =  (fst a, F.injR (snd a)) :: (FnPinjRnP p).
Proof. reflexivity. Qed.
Lemma PinjR_cons_pair : forall a c (p : Polynomial BsNn FltF), FnPinjRnP ((a,c)::p) =  (a, F.injR c) :: (FnPinjRnP p).
Proof. reflexivity. Qed.

Open Scope R_scope.

Lemma FnPantiderivative_error_correct : forall (p : Polynomial BsNn FltF) (j : Ordinal n) (x : Rn), x ∈ Dn ->
  Rdist (Pax_eval (FnPantiderivative p j) x) (RnPeval (RnPantiderivative (FnPinjRnP p) j) x) <= F.injR (FnPantiderivative_error p j).
Proof.
  intros p j x Hx. induction p.
  - simpl. rewrite -> Rdist_eq. unfold F.null. rewrite -> F.ninjr_spec. now apply Rle_refl.
  - destruct a as (a,c). 
    rewrite -> Pantiderivative_cons_pair, Pax_eval_cons.
    rewrite -> PinjR_cons. rewrite -> RnPantiderivative_cons, RnPeval_cons.
    rewrite -> FnPantiderivative_error_cons.
    transitivity ( Rdist (F.injR (F.div_near c (F.of_N (N.succ (a j)))) * phi (MIsucc a j) x) (F.injR c / NtoR (N.succ (a j)) * phi (MIsucc a j) x)
      + Rdist (Pax_eval (FnPantiderivative p j) x) (RnPeval (RnPantiderivative (FnPinjRnP p) j) x) ).
    2: transitivity ( (F.injR (div_err_up c (F.of_N (N.succ (a j))))) + (F.injR (FnPantiderivative_error p j)) ).
    -- apply Rdist_plus_compat.
    -- apply Rplus_le_compat.
       rewrite <- Rabs_dist_mult_r.
       transitivity ( Rdist (F.injR (F.div_near c (F.of_N (N.succ (a j))))) (F.injR c / NtoR (N.succ (a j))) * 1).
       apply Rmult_le_compat_l.
       ---- apply Rge_le; now apply Rdist_pos.
       ---- apply Rn_unit_dom. exact Hx.
       ---- rewrite -> Rmult_1_r. 
            assert (forall k : N, F.injR (F.of_N k) = NtoR k) as F_of_N_spec. {
              intro k. unfold F.of_N. rewrite -> F.ninjr_spec. reflexivity. } 
            replace (NtoR (N.succ (a j))) with (F.injR (F.of_N (N.succ (a j))))
              by now apply F_of_N_spec. 
            apply div_err_up_correct.
            unfold F.of_N. 
            rewrite -> F.ninjr_spec.
            now apply NtoR_succ.
       ---- exact IHp.
    -- apply Rge_le. now apply F.add_up_spec.
Qed.

Definition PMantiderivative_error (t : PolynomialModel BsNn FltF) (j : Ordinal n) : F :=
  F.add_up (t.(error)) (FnPantiderivative_error t.(polynomial) j).

Definition PMantiderivative (t : PolynomialModel BsNn FltF) (j : Ordinal n) : PolynomialModel BsNn FltF :=
  {| polynomial := FnPantiderivative t.(polynomial) j;
     error := PMantiderivative_error t j |}.

Lemma Pax_eval_RP_eval_FnPinjRnP : forall p x, Pax_eval p x = RnPeval (FnPinjRnP p) x.
Proof.
  intros p x. induction p. 1: reflexivity.
  rewrite -> Pax_eval_cons, PinjR_cons, RnPeval_cons. now rewrite -> IHp.
Qed.

Lemma MVT_bounds_gt' : forall f df e x (Hx0 : 0 < x), 
  f 0 = 0 -> (forall y, 0 <= y <= x -> derivable_pt_lim f y (df y)) ->
    (forall y, 0 <= y <= x -> Rabs (df y) <= e) -> Rabs (f x) <= (Rabs x) * e. 
Proof.
(*
  intros f df e x Hx0 Hf0 Hdf He.
  assert (forall y, 0 <= y <= x -> derivable_pt f y) as Pdf'. {
    intros y Hy. exact (derivable_pt_of_lim f y (df y) (Hdf y Hy)). }
  assert (forall y, 0 < y < x -> derivable_pt f y) as Pdf. {
    intros y Hy; exact (Pdf' y (Rlt_le_rng Hy)). }
  assert (forall y, 0 <= y <= x -> continuity_pt f y) as Cf. {
    intros y Hy. exact (derivable_continuous_pt f y (Pdf' y Hy)). }
  pose proof (MVT1 f 0 x Hx0 Pdf Cf) as [c [Hcx Hc]].
  rewrite -> (proj2 (derive_pt_eq f c (df c) (Pdf c Hcx))) in Hc.
  rewrite -> Hf0, Rminus_0_r, Rminus_0_r in Hc.
  rewrite <- Hc, -> Rabs_mult. apply Rmult_le_compat_l.
  exact (Rabs_pos x).
  apply He. exact (Rlt_le_rng Hcx).
  exact (Hdf c (Rlt_le_rng Hcx)). 
*)
Admitted.

Lemma MVT_bounds' : forall f df e b, 
  (f 0 = 0) -> (forall y, - b <= y <= b -> derivable_pt_lim f y (df y)) ->
    (forall y, -b <= y <= b -> Rabs (df y) <= e) -> 
       (forall x, -b <= x <= b -> Rabs (f x) <= (Rabs x) * e). 
Proof.
  intros f df e b Hf0 Hdf He.
  intros x Hx.
  destruct (Rtotal_order 0 x) as [Hxgt0|[Hxeq0|Hxlt0]].
  - apply (MVT_bounds_gt f df e x Hxgt0 Hf0).
    intros y Hy; apply Hdf. lra.
    intros y Hy; apply He. lra.
  - rewrite <- Hxeq0, -> Hf0, Rabs_R0, Rmult_0_l. exact (Rle_refl 0).
  - remember (-x) as nx. assert (0 < nx)%R as Hnxgt0 by lra.
    set (g := fun x => f (-x));
    set (dg := fun x => - df (-x)).
    assert (f (-0) = 0) as Hfn0 by now rewrite -> Ropp_0.
    assert (forall y, 0 <= y <= nx -> derivable_pt_lim g y (dg y)) as Hdg. {
      intros y Hy. unfold g, dg. apply derivable_pt_lim_mirr_fwd.
      rewrite -> Ropp_involutive. apply Hdf. lra.
    }
    assert (forall y, 0 <= y <= nx -> Rabs (dg y) <= e) as Hge. {
      intros y Hy. unfold dg. rewrite -> Rabs_Ropp. apply He. lra. }
    pose proof (MVT_bounds_gt g dg e nx Hnxgt0 Hfn0 Hdg Hge) as H.
    unfold g in H; rewrite -> Heqnx in H. rewrite -> Ropp_involutive, Rabs_Ropp in H.
    exact H.
Qed.

Lemma MVT_bounds : forall (f df : Rn -> R) (j : Ordinal n) (e : R) (b : R),
  (forall y, y j = 0 -> f y = 0) ->
    (forall y, Rabs (y j) <= b -> partial_derivable_pt_lim f j y (df y)) ->
      (forall y, Rabs (y j) <= b -> Rabs (df y) <= e) ->  
         (forall x, -b <= x j <= b -> Rabs (f x) <= (Rabs (x j)) * e). 
Proof.
Admitted.


Open Scope R_scope.

Theorem PMantiderivative_correct : forall (t : PolynomialModel BsNn FltF) (If f : Rn -> R) (j : Ordinal n),
  (forall x, x j = 0 -> If x = 0) -> (is_antiderivative If f j) -> 
    PMmodels D t f -> PMmodels D (PMantiderivative t j) (If).
Proof.
  unfold is_antiderivative.
  intros t If f j Hf0 HIf Ht.
  set (p := FnPinjRnP t.(polynomial)).
  set (Ip := RnPantiderivative p j).
  assert (is_antiderivative (RnPeval Ip) (RnPeval p) j) as HIp. {
    now apply RnPantiderivative_correct. }
  assert (forall (x : Rn), RnPeval (FnPinjRnP t.(polynomial)) x = Pax_eval t.(polynomial) x) as Htp. {
    intro x. induction (t.(polynomial)).
    - reflexivity.
    - rewrite -> PinjR_cons, RnPeval_cons, Pax_eval_cons.
      rewrite -> IHp0. reflexivity.
      apply RnPantiderivative_correct.
  }
  unfold PMmodels, PMantiderivative; simpl.
  unfold PMantiderivative_error.
  intros x Hx.
  transitivity ( Rdist (Pax_eval (FnPantiderivative (polynomial t) j) x) (RnPeval Ip x) + (Rdist (RnPeval Ip x) (If x)) ).
  apply Rdist_triang.
  transitivity (F.injR (FnPantiderivative_error (polynomial t) j) + F.injR (error t)).
  apply Rplus_le_compat.
  apply (FnPantiderivative_error_correct _ j x Hx).
  set (Ig := RnPeval Ip). set (g := RnPeval p). set (e := F.injR (error t)).
  assert (forall x, x ∈ D -> Rdist (g x) (f x) <= e) as Hfg. {
    clear x Hx; intros x Hx.
    unfold PMmodels in Ht.
    specialize (Ht x Hx).
    replace (Pax_eval (polynomial t) x) with (g x) in Ht.
    exact Ht.
    unfold g, p.
    symmetry.
    admit.
  }
  set (Ih := fun x => Ig x - If x).
  set (h := fun x => g x - f x).
  assert (forall x, x j = 0 -> If x = 0) as HIf0. { admit. }
  assert (forall x, x j = 0 -> Ig x = 0) as HIg0. { exact (RnPantiderivative_0 p j). }
  assert (forall x, x j = 0 -> Ih x = 0) as HIh0. { intros x' Hx'. unfold Ih. rewrite -> HIf0, HIg0. now rewrite -> Rminus_0_r. exact Hx'. exact Hx'. }
  assert (forall y, Rabs (y j) <= 1 -> is_antiderivative_at Ih h j y) as HIh. {
    intros y Hy. apply derivable_pt_lim_minus. apply HIp. apply HIf. }
  assert (forall y, Rabs (y j) <= 1 -> Rabs (h y) <= e) as Hey. {
    intros y Hy. unfold h, minus_fct. admit. }
  pose proof (MVT_bounds Ih h j e 1 HIh0 HIh Hey).
  unfold h, minus_fct in H.
  transitivity (Rabs (x j) * e). { apply H. now apply (Rabs_ivl _ _ (Hx j)). }
  transitivity (1*e). apply Rmult_le_compat_r.
  transitivity (Rdist (g x) (f x)). 
  - apply Rge_le; now apply Rdist_pos. 
  - apply Hfg. exact Hx.
  - exact (Hx j).
  - rewrite -> Rmult_1_l; now apply Rle_refl.
  - rewrite -> Rplus_comm. apply Rge_le. now apply F.add_up_spec.
Admitted.

Close Scope R_scope.

End PolynomialModelMultivariateAntiderivative.
