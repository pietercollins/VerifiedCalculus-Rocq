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
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import NArith.

Require Export Words.
Require Export PolynomialModels.

From Stdlib Require Import Lra.



Definition Vec (n : nat) (T : Type) := (Ordinal n) -> T.

Local Lemma Neqb_good : forall (a1 a2 b1 b2 : N), (a1 =? a2)%N = (b1 =? b2)%N <-> (a1=a2 <-> b1=b2).
Proof.
  intros a1 a2 b1 b2.
  remember ((a1 =? a2)%N) as pa. 
  apply eq_sym in Heqpa.
  remember ((b1 =? b2)%N) as pb. 
  apply eq_sym in Heqpb.
  destruct pa; destruct pb.
  - rewrite -> N.eqb_eq in *. tauto.
  - rewrite -> N.eqb_eq, -> N.eqb_neq in *.
    split. intro Hf; discriminate Hf. tauto.
  - rewrite -> N.eqb_eq, -> N.eqb_neq in *.
    split. intro Hf; discriminate Hf. tauto.
  - rewrite -> N.eqb_neq in *. tauto.
Qed.



Module Index.

Abbreviation add := N.add.

Lemma add_lt_mono_l : forall (a1 b2 c2 : N),
  N.lt b2 c2 -> N.lt (add a1 b2) (add a1 c2).
Proof.
  intros a b c Hbc.
  exact (proj1 (N.add_lt_mono_l _ _ _) Hbc).
Qed.

Infix "<" := lt.
Infix "+" := add.

Definition uniomial (n : N) : R -> R := 
  fun x => RpowN x n.

Lemma uninomial_basis_add : forall (a b : N) (x : R),
  uniomial (add a b) x = uniomial a x * uniomial b x.
Proof.
  intros a b x.
  unfold uniomial.
  unfold RpowN. rewrite <- pow_add, <- N2Nat.inj_add. f_equal.
Qed.

End Index.


Module MultiIndex.

Declare Scope MultiIndex_scope.
Delimit Scope MultiIndex_scope with MI.
Open Scope MultiIndex_scope.

Definition MultiIndex (n : nat) := Vec n N.

Definition add {n : nat} (a1 a2 : MultiIndex n) : MultiIndex n :=
  fun k => (a1 k + a2 k)%N.

Lemma add_comm_eqv {n : nat} : forall (a1 a2 : MultiIndex n) (k : Ordinal n), (add a1 a2) k = (add a2 a1 k).
Proof. intros a1 a2 k. apply N.add_comm. Qed.

Definition shft {n : nat} {T : Type} (w : Wrd (S n) T) : Wrd n T :=
  fun k => w (ord_succ k).

Lemma add_shift {n : nat} : forall (a1 a2 : MultiIndex (S n)) (k : Ordinal n),
  (add (shft a1) (shft a2)) k = shft (add a1 a2) k.
Proof. trivial. Qed.

Fixpoint lexicographic_less {n : nat} : Wrd n N -> Wrd n N -> bool :=
  match n with
  | O => fun _ _ => false
  | S n =>
      let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
        fun a1 a2 => if (N.eqb (a1 i0) (a2 i0)) then @lexicographic_less n (shft a1) (shft a2) else (a1 i0 <? a2 i0)%N
  end.

Lemma lexicographic_less_succ {n : nat} : forall (a1 a2 : Wrd (S n) N),
  lexicographic_less a1 a2 = 
    let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      if (N.eqb (a1 i0) (a2 i0)) then lexicographic_less (shft a1) (shft a2) else (a1 i0 <? a2 i0)%N.
Proof. trivial. Qed.


Lemma add_lexicographic_less_mono_l : forall {n : nat} (a1 b2 c2 : MultiIndex n),
  lexicographic_less b2 c2 = true -> lexicographic_less (add a1 b2) (add a1 c2) = true.
Proof.
(*
  intro n.
  induction n.
  - simpl. tauto.
  - intros a b c Hbc.
    rewrite -> lexicographic_less_succ.
    set (i0 := ord 0 (Nat.lt_0_succ n)).
    assert ((add a b i0 =? add a c i0)%N = (b i0 =? c i0)%N) as H0. {
      apply Neqb_good.
      split. now apply Nplus_reg_l. intro H; unfold add; simpl; f_equal; exact H.
    }
    rewrite -> H0.
    rewrite -> lexicographic_less_succ in Hbc.
    remember (b i0 =? c i0)%N as p. apply eq_sym in Heqp. 
    destruct p.
    -- (* Case b0 = c0 *) 
       simpl in Hbc, Heqp. unfold i0 in Heqp. rewrite -> Heqp in Hbc.
       apply IHn. exact Hbc.
    -- (* Case b0 <> c0 *) 
       simpl in Hbc, Heqp. unfold i0 in Heqp. rewrite -> Heqp in Hbc.
       exact (proj1 (N.add_lt_mono_l _ _ _) Hbc).
*)
Admitted.

Open Scope I_scope.
Infix "<?" := lexicographic_less.
Infix "<" := (fun (i1 i2 : I) => lexicographic_less i1 i2 = true).
Infix "+" := add.
Close Scope I_scope.
Delimit Scope I_scope with I.


Fixpoint multinomial {n : nat} : (MultiIndex n) -> (Vec n R) -> R := 
  match n with
  | O => fun _ _ => 1
  | S n =>
      let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      fun a x => (RpowN (x i0) (a i0)) * @multinomial n (shft a) (shft x)
  end.

Lemma multinomial_succ {n : nat} (a : MultiIndex (S n)) (x : Vec (S n) R) : 
  multinomial a x = 
    let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      RpowN (x i0) (a i0) * multinomial (shft a) (shft x).
Proof. trivial. Qed.

Lemma multinomial_basis_add {n : nat} : forall (a b : MultiIndex n) (x : Vec n R),
  multinomial (add a b) x = multinomial a x * multinomial b x.
Proof.
  induction n.
  - intros a b x. now rewrite -> Rmult_1_r.
  - intros a b x.
    repeat (rewrite -> multinomial_succ).
    set (i0 := ord 0 (Nat.lt_0_succ n)); simpl.
    replace (multinomial (shft (a+b)) (shft x)) with (multinomial (shft a + shft b) (shft x)) by f_equal.
    rewrite -> IHn.
    replace (RpowN (x i0) (add a b i0)) with (RpowN (x i0) (a i0) * RpowN (x i0) (b i0)).
    -- ring.
    -- unfold RpowN. rewrite <- pow_add. rewrite <- N2Nat.inj_add. f_equal.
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
    -- unfold RpowN. apply Rabs_pow_le_1. now apply Hx.
    -- apply IHn. unfold shft. intro k. exact (Hx (ord_succ k)).
Qed.

Close Scope MultiIndex_scope.

End MultiIndex.


Section Polynomial_Model_Monomial_Scale.

Import MultiIndex.


Context `{I : Type}.
Context `{ltbI : I -> I -> bool }.
Context `{OrderI : Order I (fun i1 i2 => ltbI i1 i2 = true)}.
Context `{lt_eq_lt_decI : let ltI := fun i1 i2 => ltbI i1 i2 = true in forall i1 i2 : I, {ltI i1 i2} + {eq i1 i2} + {ltI i2 i1}}.
Context `{addI : I -> I -> I}.
Context `{X : Type} `{phi : I -> X -> R}.
Context `{F : Type} `{FltF : Float F}.
Context `{D : Ensemble X}.

Definition ltI :=  fun i1 i2 => ltbI i1 i2 = true.
Axiom Iadd_lt_mono_l : forall (a1 b2 c2 :  I), ltI (addI a1 b2) (addI a1 c2) <-> ltI b2 c2.
Axiom Iunit_basis : forall (i :  I) (x : X), (x ∈ D) -> Rabs (phi i x) <= 1.
Axiom Ibasis_add : forall a1 a2 x, phi (addI a1 a2) x = (phi a1 x) * (phi a2 x).

Infix "+" := addI.



(* Add a to each index of p *)
Fixpoint Pmonomial_scale (a : I) (p : list (I*F)) : list (I*F) :=
    match p with
    | nil => nil
    | t0 :: p1 => ( a + fst t0 , snd t0) :: Pmonomial_scale a p1
    end.

Lemma Pmonomial_scale_nil : forall n, Pmonomial_scale n nil = nil.
Proof.
 intros; trivial.
Qed.

Lemma Pmonomial_scale_cons : forall a t0 p1, 
  Pmonomial_scale a (t0 :: p1) = ( a + fst t0 , snd t0) :: Pmonomial_scale a p1.
Proof.
 intros; trivial.
Qed.

Lemma Pmonomial_scale_sorted : forall a p, 
  is_sorted_fst ltI p -> is_sorted_fst ltI (Pmonomial_scale a p).
Proof.
 intros a;
 induction p as [|t0 [|t1 p2]].
  (* nil *)
  intros H; trivial.
  (* a :: nil *)
  intros H_a; constructor 2.
  (* a :: p *)
  intros H_aap.
  assert (H_ap:is_sorted_fst ltI (t1 :: p2)); [apply is_sorted_fst_cons_inv with (fst t0,snd t0); rewrite <- (surjective_pairing); exact H_aap|].
  rewrite Pmonomial_scale_cons.
  apply (is_sorted_fst_cons (a+(fst t0),snd t0) (Pmonomial_scale a (t1 :: p2))
                         (a+(fst t1),snd t1) ); trivial.
   2: inversion H_aap; injection H1; intros; subst t1; trivial; apply IHp; assumption.
   simpl.
   apply Iadd_lt_mono_l. exact (is_sorted_fst_cons_lt _ _ _ H_aap).
Qed.

Definition PMmonomial_scale (a : I) (t : @PolynomialModel I X ltbI phi F FltF) : @PolynomialModel I X ltbI phi F FltF :=
 {| polynomial := Pmonomial_scale a t.(polynomial)
  ; error := t.(error) |}.

Close Scope nat_scope.


Open Scope R_scope.



Lemma Pmonomial_scale_ax_eval : forall (b : I) (p : list (I * F)) (x : X),
               @Pax_eval I ltbI X phi F FltF (Pmonomial_scale b p) x = phi b x * @Pax_eval I ltbI X phi F FltF p x.
Proof.
  intros b p x.
  induction p as [|(a0,c0) p1].
  - simpl. ring.
  - rewrite -> Pmonomial_scale_cons.
    rewrite -> Pax_eval_cons.
    rewrite -> Pax_eval_cons.
    rewrite -> IHp1; clear IHp1.
    simpl.
    remember (Pax_eval p1 x) as p1x; clear Heqp1x.
    rewrite -> Ibasis_add.
    ring.
Qed.


Theorem PMmonomial_scale_correct : forall a t f, PMmodels D t f ->
     PMmodels D (PMmonomial_scale a t) (fun x => (phi a x)* f(x)).
Proof.
  intros a t f H x Hx.
  assert (H_err_nonneg:=PMerror_nonneg t f H).
  specialize (H x Hx).
  stepl (Rabs ((phi a x)*((Pax_eval t.(polynomial) x)-(f x)))).
  - apply Rle_trans with (Rabs ((phi a x) * F.injR (error t))).
    --  do 2 rewrite Rabs_mult; apply Rmult_le_compat_l;
        [ apply Rabs_pos
          | apply Rle_trans with (F.injR (error t)); trivial; apply Rle_abs].
    -- rewrite Rabs_mult.
       rewrite (Rabs_pos_eq (F.injR (error t)) H_err_nonneg).
       stepr (1* (F.injR (error t))) by (simpl; ring).
       apply Rmult_le_compat_r; trivial.
       exact (Iunit_basis _ _ Hx).
  - destruct t as [p e]. simpl in *.
  set (p_x:= Pax_eval p x) in *.
  set (x_a_p_x:= Pax_eval (Pmonomial_scale a p) x).
  f_equal.
  assert(H_ev:x_a_p_x= (phi a x)*p_x); [subst x_a_p_x; subst p_x; simpl in *; apply Pmonomial_scale_ax_eval|].
  rewrite H_ev; ring.
Qed.

Close Scope R_scope.

End Polynomial_Model_Monomial_Scale.