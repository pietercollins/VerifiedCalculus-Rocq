(******************************************************************************
 *  Functions/PolynomialModelsMultivariateAntiderivative.v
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

Require Export PolynomialBases.
Require Export PolynomialModel.
Require Export PolynomialModelMonomialScale.
Require Export PolynomialModelUnivariateAntiderivative.

From Stdlib Require Import Recdef.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lra.

Require Import IntAddenda.
Require Import RealAddenda.

Import MultiIndex.

Section PolynomialModelMultivariateAntiderivatve_section.

Abbreviation replace := MI.replace.
Abbreviation remove := MI.remove.
Abbreviation inject := MI.inject.

Context `{F : Type} `{FltF : Float F}.

Context `{n : nat}.

Definition I := MultiIndex n.
Definition BsI := @RnBasis.BsNn n.
Definition X := Vec n R.

Definition D (x : X) := forall k, Rabs (x k) <= 1.
Definition phi := @multinomial n.
Definition RnPolynomial := list (I * R).
Abbreviation Rn := X.


Open Scope I_scope.
Infix "<?" := lexicographic_ltb.
Infix "<" := lexicographic_lt.
Infix "+" := MI.add.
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

Fixpoint RnPantiderivative (p : RnPolynomial) (j : Ordinal n) : RnPolynomial :=
  match p with
  | nil => nil
  | (a,c) :: p' => ( MI.succ a j, Rdiv c (NtoR (N.succ (a j))) ) :: RnPantiderivative p' j
  end.

Lemma RnPantiderivative_cons : forall t (p : RnPolynomial) j, 
  RnPantiderivative (t::p) j = ( MI.succ (fst t) j , Rdiv (snd t) (NtoR (N.succ ((fst t) j))) ) :: RnPantiderivative p j.
Proof. destruct t; reflexivity. Qed.

(*
Lemma RnPantiderivative_0' : forall (p : RnPolynomial) (j : Ordinal n) (x : Missing n j R), 
  RnPeval (RnPantiderivative p j) (inject x 0) = 0.
Proof.
  intros p; induction p.
  - reflexivity.
  - intros j x.
    destruct a as (a,c).
    rewrite -> RnPantiderivative_cons, RnPeval_cons. simpl.
    rewrite -> IHp, -> Rplus_0_r. 
    replace (phi (succ a j) (inject x 0)) with 0.
    now rewrite -> Rmult_0_r.
    apply eq_sym. 
    apply (pow_multinomial_0 _ _ j).
    -- unfold add. replace ((MI.succ a j) j) with (N.succ (a j))%N. lia.
       unfold MI.succ. destruct (Nat.eq_dec j j) as [_|H]. rewrite -> replace_at_eq; reflexivity. exfalso; apply H; trivial.
    -- unfold inject. destruct (Nat.eq_dec j j) as [_|H]. reflexivity. exfalso; apply H; trivial.
Qed.
*)

Lemma RnPantiderivative_0 : forall (p : RnPolynomial) (j : Ordinal n) (x : Wrd n R), 
  (x j = 0) -> RnPeval (RnPantiderivative p j) x = 0.
Proof.
  intros p; induction p.
  - reflexivity.
  - intros j x Hx.
    destruct a as (a,c).
    rewrite -> RnPantiderivative_cons, RnPeval_cons. simpl.
    rewrite -> (IHp j x Hx), -> Rplus_0_r. 
    replace (phi (MI.succ a j) x) with 0.
    now rewrite -> Rmult_0_r.
    apply eq_sym. 
    apply (multinomial_0 _ _ j).
    -- unfold MI.add. replace ((MI.succ a j) j) with (N.succ (a j))%N. lia.
       unfold MI.succ. destruct (Nat.eq_dec j j) as [_|H]. rewrite -> MI.replace_at_eq; reflexivity. exfalso; apply H; trivial.
    -- exact Hx.
Qed.


Definition partial_derivable_pt_lim {n : nat} (If : Vec n R -> R) (j : Ordinal n) (x : Vec n R) (l : R) := 
  derivable_pt_lim (fun t => If (MI.replace x j t)) (x j) l.

Definition is_antiderivative_at (If f : Rn -> R) (j : Ordinal n) (x : Wrd n R) :=
  derivable_pt_lim (fun t => If (MI.replace x j t)) (x j) (f x) .

Definition is_antiderivative (If f : Rn -> R) (j : Ordinal n) :=
  forall (x : Wrd n R), derivable_pt_lim (fun t => If (replace x j t)) (x j) (f x) .

Theorem RnPantiderivative_correct : forall (p : RnPolynomial) (j : Ordinal n),
  is_antiderivative (RnPeval (RnPantiderivative p j)) (RnPeval p) j.
Proof.
  unfold is_antiderivative.
  intros p j x.
  induction p.
  - simpl. now apply derivable_pt_lim_const.
  - destruct a as (a,c). rewrite -> RnPantiderivative_cons.
    rewrite -> RnPeval_cons.
    apply ( derivable_pt_lim_ext (plus_fct (fun t => c * (phi (MI.succ a j) (replace x j t) / NtoR (N.succ (a j))))
              (fun t => RnPeval (RnPantiderivative p j) (replace x j t))) ). {
      intro w; rewrite -> RnPeval_cons. simpl. unfold plus_fct. lra. }
    apply derivable_pt_lim_plus.
    -- simpl.
       apply derivable_pt_lim_scal.
       replace (phi a x) with
         (multinomial_missing (remove a j) (remove x j) * (NtoR (N.succ (a j)) * (RpowN (x j) (a j))) / (NtoR (N.succ (a j)))).
       apply ( derivable_pt_lim_ext (fun t => multinomial_missing (remove a j) (remove x j) * (RpowN t (N.succ (a j)) / NtoR (N.succ (a j)))) ). {
         intro t. rewrite <- (multinomial_missing_remove j). rewrite -> Rmult_div_assoc. f_equal. f_equal.
         - destruct j as [j pj].
           unfold remove, MI.succ.
           apply multinomial_missing_extensional. 
           -- intros [k [pk pjk]]. simpl in pjk. remember (Nat.eq_dec j k) as b. destruct b. 
              contradiction (pjk (eq_sym e)).
              simpl. rewrite -> MI.replace_at_neq. reflexivity. now apply ord_neq.
           -- intros [k [pk pjk]]. simpl in pjk. remember (Nat.eq_dec j k) as b. destruct b. 
              contradiction (pjk (eq_sym e)).
              unfold replace. simpl. rewrite <- Heqb. reflexivity.
         - f_equal. now rewrite -> MI.replace_at_eq. unfold MI.succ; destruct (Nat.eq_dec j j). 
           now rewrite -> MI.replace_at_eq. rewrite -> MI.replace_at_eq; reflexivity.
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



Import RnBasis.

Fixpoint FnPantiderivative (p : Polynomial BsNn FltF) (j : Ordinal n) : Polynomial BsNn FltF :=
  match p with
  | nil => nil
  | (a0,c0) :: p1 => ( MI.succ a0 j , F.div near c0 (F.of_N (N.succ (a0 j))) ) :: FnPantiderivative p1 j
  end.

Lemma FnPantiderivative_nil : forall (j : Ordinal n), FnPantiderivative nil j = nil.
Proof. reflexivity. Qed.

Lemma FnPantiderivative_cons : forall t p j, 
  FnPantiderivative (t::p) j = ( MI.succ (fst t) j , F.div_near (snd t) (F.of_N (N.succ ((fst t) j))) ) :: FnPantiderivative p j.
Proof. destruct t. reflexivity. Qed.

Lemma Pantiderivative_cons : forall a c p j, 
  FnPantiderivative ((a,c)::p) j = ( MI.succ a j , F.div_near c (F.of_N (N.succ (a j))) ) :: FnPantiderivative p j.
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
      apply is_sorted_fst_cons_tail with (a0,c0). exact H2. }
    rewrite FnPantiderivative_cons.
    remember (MI.succ a0 j , F.div near c0 (F.of_N (N.succ (a0 j)))) as b0.
    remember (MI.succ a1 j, F.div near c1 (F.of_N (N.succ (a1 j)))) as b1.
    assert (hd_error (FnPantiderivative ((a1,c1)::p2) j) = Some b1) as Hhd. {
      unfold hd_error. rewrite -> Heqb1, FnPantiderivative_cons. reflexivity. }
    assert ((fst b0 < fst b1)%I) as Hb01. {
      replace (fst b0) with (MI.succ a0 j) by now rewrite -> Heqb0.
      replace (fst b1) with (MI.succ a1 j) by now rewrite -> Heqb1.
      apply (proj1 (lex_succ_lt_mono a0 a1 j)). exact Ha01.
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

Open Scope R_scope.

Lemma FnPantiderivative_error_correct : forall (p : Polynomial BsNn FltF) (j : Ordinal n) (x : Rn), x ∈ Dn ->
  Rdist (Pax_eval (FnPantiderivative p j) x) (RnPeval (RnPantiderivative (FnPinjRnP p) j) x) <= F.injR (FnPantiderivative_error p j).
Proof.
  intros p j x Hx. induction p.
  - simpl. rewrite -> Rdist_eq. unfold F.null. rewrite -> F.ninjr_spec. now apply Rle_refl.
  - destruct a as (a,c). 
    rewrite -> Pantiderivative_cons, Pax_eval_cons.
    rewrite -> PinjR_cons. rewrite -> RnPantiderivative_cons, RnPeval_cons.
    rewrite -> FnPantiderivative_error_cons.
    transitivity ( Rdist (F.injR (F.div_near c (F.of_N (N.succ (a j)))) * phi (MI.succ a j) x) (F.injR c / NtoR (N.succ (a j)) * phi (MI.succ a j) x)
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


Lemma derivable_pt_lim_same : forall f1 x1 l1 f2 x2 l2,
  (forall x, f1 x = f2 x) -> (x1 = x2) -> (l1 = l2) -> 
    (derivable_pt_lim f1 x1 l1 -> derivable_pt_lim f2 x2 l2).
Proof.
  intros f1 x1 l1 f2 x2 l2 Hf Hx Hl. intro Hd.
  rewrite <- Hx, <- Hl. now apply (derivable_pt_lim_ext f1 _ _ _ Hf Hd). 
Qed.

Definition ord_eq_dec {m} : forall k1 k2 : Ordinal m, {k1 = k2} + {k1 <> k2}.
Proof. intros k1 k2. destruct (Nat.eq_dec k1 k2). left. now apply ord_eq. right. now apply ord_neq. Qed.

Lemma replace_with_eq {T m} : forall (w : Wrd m T) j, replace w j (w j) = w.
Proof. intros w j. apply wrd_eq; intro k. destruct (ord_eq_dec j k). 
  rewrite -> MI.replace_at_eq by assumption; now rewrite -> e. 
  rewrite -> MI.replace_at_neq by assumption; reflexivity.
Qed.
  
Lemma MVTn_bounds : forall (f df : Rn -> R) (j : Ordinal n) (e : R) (B : Wrd n R),
  (forall y, (y j = 0 -> f y = 0)) ->
    (forall y, (forall k, Rabs (y k) <= B k) -> partial_derivable_pt_lim f j y (df y)) ->
      (forall y, (forall k, Rabs (y k) <= B k) -> Rabs (df y) <= e) ->  
         (forall x, (forall k, Rabs (x k) <= B k) -> Rabs (f x) <= (Rabs (x j)) * e). 
Proof.
  intros f df j e B Hy0 Hdf Hb.
  set (dg := fun w => fun t => df (replace w j t)).
  set (g := fun w => fun t => f (replace w j t)).
  set (Bj := B j).
  assert (forall w, (forall k, Rabs (w k) <= B k) -> forall t, -Bj <= t <= Bj -> 
      Rabs (g w t) <= (Rabs t) * e) as H. {
    intros w Hw. apply (MVT_bounds (g w) (dg w)).
    - unfold g. apply Hy0. rewrite -> MI.replace_at_eq; reflexivity.
    - intros t Ht. unfold partial_derivable_pt_lim in Hdf.
      unfold g. 
      specialize (Hdf (replace w j t)).
      apply (derivable_pt_lim_same (fun s => f (replace (replace w j t) j s))
        (replace  w j t j) (df (replace w j t))).
      -- intro s. f_equal. apply wrd_eq; intro k.
         destruct (ord_eq_dec j k).
         now rewrite -> MI.replace_at_eq, -> MI.replace_at_eq .
         repeat rewrite -> MI.replace_at_neq by (exact n0). reflexivity. 
      -- now rewrite -> MI.replace_at_eq.
      -- now unfold dg.
      -- apply Hdf. intro k. destruct (ord_eq_dec j k).
         rewrite -> MI.replace_at_eq. rewrite <- e0. now apply Rabs_le. exact e0.
         rewrite -> MI.replace_at_neq by assumption. exact (Hw k).
    - intros t Ht. apply Hb. intro k. destruct (ord_eq_dec j k).
      rewrite -> MI.replace_at_eq. rewrite <- e0. now apply Rabs_le. exact e0.
      rewrite -> MI.replace_at_neq by assumption. exact (Hw k).
  }
  clear Hb. intros x Hb. 
  unfold g in H. 
  specialize (H x Hb (x j)).
  replace (replace  x j (x j)) with x in H. apply H.
  - apply Rabs_ivl. exact (Hb j). 
  - now rewrite -> replace_with_eq.
Qed.


Theorem PMantiderivative_correct : forall (t : PolynomialModel BsNn FltF) (If f : Rn -> R) (j : Ordinal n),
  (forall x, x j = 0 -> If x = 0) -> (is_antiderivative If f j) -> 
    PMmodels D t f -> PMmodels D (PMantiderivative t j) (If).
Proof.
  unfold is_antiderivative.
  unfold PMmodels, PMantiderivative; simpl.
  intros t If f j Hf0 HIf Ht.
  set (p := FnPinjRnP t.(polynomial)).
  set (Ip := RnPantiderivative p j).
  assert (is_antiderivative (RnPeval Ip) (RnPeval p) j) as HIp. {
    now apply RnPantiderivative_correct. }
  assert (forall (p : Polynomial BsNn FltF) (x : Rn), RnPeval (FnPinjRnP p) x = Pax_eval p x) as Htp. {
    clear p Ip HIp; intros p x.
    induction p.
    - reflexivity.
    - rewrite -> PinjR_cons, RnPeval_cons, Pax_eval_cons. simpl.
      rewrite -> IHp. reflexivity.
  }
  unfold PMantiderivative_error.
  intros x Hx.
  transitivity ( Rdist (Pax_eval (FnPantiderivative (polynomial t) j) x) (RnPeval Ip x)
    + (Rdist (RnPeval Ip x) (If x)) ).
  apply Rdist_triang.
  transitivity (F.injR (FnPantiderivative_error (polynomial t) j) + F.injR (error t)).
  apply Rplus_le_compat.
  apply (FnPantiderivative_error_correct _ j x Hx).
  set (Ig := RnPeval Ip). set (g := RnPeval p). set (e := F.injR (error t)).
  assert (forall x, x ∈ D -> Rdist (g x) (f x) <= e) as Hfg. {
    clear x Hx; intros x Hx.
    specialize (Ht x Hx).
    replace (Pax_eval (polynomial t) x) with (g x) in Ht.
    exact Ht.
    unfold g, p.
    now apply Htp.
  }
  set (B := (fun k => 1) : Wrd n R).
  set (Ih := fun x => Ig x - If x).
  set (h := fun x => g x - f x).
  assert (forall x, x j = 0 -> If x = 0) as HIf0. { assumption. }
  assert (forall x, x j = 0 -> Ig x = 0) as HIg0. { 
    exact (RnPantiderivative_0 p j). }
  assert (forall x, x j = 0 -> Ih x = 0) as HIh0. { 
    intros x' Hx'. unfold Ih. rewrite -> HIf0, HIg0. now rewrite -> Rminus_0_r. exact Hx'. exact Hx'. }
  assert (forall y, y ∈ D -> is_antiderivative_at Ih h j y) as HIh. {
    intros y Hy. apply derivable_pt_lim_minus. apply HIp. apply HIf. }
  assert (forall y, y ∈ D -> Rabs (h y) <= e) as Hey. {
    intros y Hy. unfold h, minus_fct. specialize (Hfg y Hy). unfold Rdist in Hfg. exact Hfg. }
  pose proof (MVTn_bounds Ih h j e B HIh0 HIh Hey).
  unfold h, minus_fct in H.
  transitivity (Rabs (x j) * e). { apply H. intro k. exact (Hx k). }
  transitivity (1*e). apply Rmult_le_compat_r.
  transitivity (Rdist (g x) (f x)). 
  - apply Rge_le; now apply Rdist_pos. 
  - apply Hfg. exact Hx.
  - exact (Hx j).
  - rewrite -> Rmult_1_l; now apply Rle_refl.
  - rewrite -> Rplus_comm. apply Rge_le. now apply F.add_up_spec.
Qed.

Close Scope R_scope.

End PolynomialModelMultivariateAntiderivatve_section.
