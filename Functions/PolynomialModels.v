(******************************************************************************
 *  Functions/PolynomialModels.v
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
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import NArith.

From Stdlib Require Export Reals.
From Stdlib Require Export Reals.Rbase.
From Stdlib Require Export Reals.Rfunctions.
From Stdlib Require Export Reals.Rbasic_fun.
From Stdlib Require Export Reals.Rbasic_fun.
From Stdlib Require Export Reals.Rdefinitions.

From Stdlib Require Export List.

From Stdlib Require Import Recdef.
From Stdlib Require Import Lia.

Require Import Utilities.Words.
Require Export RealAddenda.
Require Export Floats.

Require Export Bounds.



Declare Scope I_scope.
Delimit Scope I_scope with I.

Inductive is_sorted_fst {I C : Type} {ltI : Relation I} : list (I*C) -> Prop :=
   | is_sorted_fst_nil : is_sorted_fst nil
   | is_sorted_fst_one : forall x, is_sorted_fst (cons x nil)
   | is_sorted_fst_cons : forall x0 xs x1, head xs = Some x1 -> 
       ltI (fst x0) (fst x1) -> is_sorted_fst xs -> is_sorted_fst (cons x0 xs).

Arguments is_sorted_fst {I C} (ltI).

Lemma is_sorted_fst_cons_inv {I C} {ltI : Relation I} : forall (x:I*C) xs, 
  is_sorted_fst ltI (cons x xs) -> is_sorted_fst ltI xs.
Proof.
 intros x xs Hx; inversion Hx; trivial; apply is_sorted_fst_nil.
Qed.

Lemma is_sorted_fst_cons_lt {I C} {ltI : Relation I} : forall x0 x1 (xs2 : list (I*C)), 
  is_sorted_fst ltI (x0 :: x1 :: xs2) -> ltI (fst x0) (fst x1).
Proof.
 intros x0 x1 xs2 Hxs. inversion Hxs. injection H1; intros H_; subst x1; assumption.
Qed.


Definition element {X : Type} (x : X) (A : Ensemble X) := Ensembles.In X A x.
Infix "∈" := element (at level 70, no associativity).

Module I.

Class Basis (I : Type) := { 
  ltb : I -> I -> bool;
  lt : I -> I -> Prop;
  le : I -> I -> Prop := fun i1 i2 => lt i1 i2 \/ eq i1 i2; 
  lt_irrefl : forall (i : I), lt i i -> False;
  lt_trans : forall (i1 i2 i3 : I), lt i1 i2 -> lt i2 i3 -> lt i1 i3;
  lt_eq_lt_dec : forall i1 i2, {lt i1 i2} + {eq i1 i2} + {lt i2 i1};
  ltb_lt_spec : forall i1 i2, ltb i1 i2 = true <-> lt i1 i2; 
  add : I -> I -> I;
  add_lt_mono_l : forall j1 j2 i, lt j1 j2 <-> lt (add i j1) (add i j2);
  X : Type;
  phi : I -> X -> R;
  D : Ensemble X;
  unit_dom : forall (i : I) (x : X), (x ∈ D) -> (Rabs (phi i x) <= 1)%R;
  basis_add : forall (i1 i2 : I) (x : X), phi (add i1 i2) x = (phi i1 x) * (phi i2 x);
}.
Section IBasis_section.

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
Definition is_sorted_fst {C} := @PolynomialModels.is_sorted_fst I C lt.
End IBasis_section.

Open Scope I_scope.
Infix "<" := lt.
Infix "<?" := ltb.
Infix "<=" := le.
Close Scope I_scope.

Bind Scope I_scope with Basis.

End I.

Abbreviation Basis := I.Basis.


Definition Polynomial {I F : Type} {BsI : Basis I} {FltF : Float F} := list (I*F).
Arguments Polynomial {I F} (BsI FltF).

Record PolynomialModel {I F : Type} {BsI : Basis I} {FltF : Float F} :=
  { polynomial : Polynomial BsI FltF; error: F; }.
Arguments PolynomialModel {I F} (BsI FltF).

Arguments Build_PolynomialModel {I F} (BsI FltF).

Section Polynomial_Models.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.

Fixpoint Pax_eval (p : Polynomial BsI FltF) (x : X) : R :=
  match p with
  | nil => 0
  | t0 :: p1 =>  (F.injR (snd t0) * (I.phi (fst t0) x)) + Pax_eval p1 x
  end.

Definition PMmodels 
    (D : Ensemble X) (t : PolynomialModel BsI FltF) (f : X -> R) := 
  forall x, x ∈ D -> (Rabs ((Pax_eval t.(polynomial) x) - f(x)) <= F.injR (t.(error)))%R .

Definition Ptail (p : Polynomial BsI FltF) : Polynomial BsI FltF :=
  tail p.

Lemma Pax_eval_nil : forall x,
  @Pax_eval nil x = 0.
Proof. trivial. Qed.

Lemma Pax_eval_cons: forall t0 p1 x,
  Pax_eval (t0 :: p1) x = (F.injR (snd t0)) * (phi (fst t0) x) + Pax_eval p1 x.
Proof. trivial. Qed.

(* Polynomial norm : || p || = \sum_u |a_i| *)
Function Pnorm (p : Polynomial BsI FltF) : F :=
  match p with
  | nil  => F.null
  | t0 :: p1 => F.add_up (F.abs_exact (snd t0)) (Pnorm p1)
  end.

Lemma Pnorm_nil : Pnorm nil = F.null.
Proof. trivial. Qed.

Lemma Pnorm_cons : forall t0 p1,
  Pnorm (t0 :: p1) = F.add_up (F.abs_exact (snd t0)) (Pnorm p1).
Proof. trivial. Qed.

Lemma Pnorm_cons_pair : forall i0 c0 p1,
  Pnorm ((i0,c0) :: p1) = F.add_up (F.abs_exact c0) (Pnorm p1).
Proof. trivial. Qed.

Lemma Pnorm_correct {D : Ensemble X} (unit_dom : forall (i : I) (x : X), (x ∈ D) -> (Rabs (phi i x) <= 1)%R) :
 forall p x, x ∈ D -> (Rabs (Pax_eval p x) <= F.injR (Pnorm p))%R.
Proof.
  intros p.
  intros x Hx.
  induction p as [|(i0,c0) p].
  - rewrite -> Pax_eval_nil, Pnorm_nil.
    unfold F.null; rewrite F.ninjr_spec; rewrite Rabs_R0; auto with real.
  - rewrite -> Pax_eval_cons.
    rewrite -> Pnorm_cons.
    apply Rle_trans with ( (F.injR (F.abs_exact c0)) + F.injR (Pnorm p) ); [| apply Rge_le; apply F.add_up_spec].
    apply Rle_trans with ( (Rabs (F.injR c0 * (phi i0 x))) + (Rabs (Pax_eval p x))); [apply Rabs_triang|].
    apply Rplus_le_compat; [|apply IHp].
    rewrite F.abs_exact_spec.
    rewrite Rabs_mult.
    stepr (Rabs (F.injR c0)*1) by ring.
    apply Rmult_le_compat_l; [apply Rabs_pos|].
    exact (unit_dom i0 x Hx).
Qed.


Context `{D : Ensemble X}.
Axiom unit_dom : forall (i : I) (x : X), (x ∈ D) -> (Rabs (phi i x) <= 1)%R. 
Axiom unit_dom_inhabited : exists x, x ∈ D.

Axiom Izero : I.
Axiom phi0_unit : forall x, phi Izero x = 1.

Context `{n : nat}.
Axiom Bphi : I -> ( (Ordinal n) -> @Bounds F FltF ) -> @Bounds F FltF.
Axiom Bmodels : ( (Ordinal n) -> @Bounds F FltF ) -> X -> Prop.
Axiom Bphi_correct : forall i x y, Bmodels x y -> Bnds.models (Bphi i x) (phi i y).

Open Scope R_scope.

Function PMnorm (t : PolynomialModel BsI FltF) : F :=
  F.add up (Pnorm t.(polynomial)) t.(error).

(* `multiplying' by polynomial norm *)
Definition Pscale_norm e sp := F.mul_up e (Pnorm sp).

Definition Pdifference (p : Polynomial BsI FltF) (f:X->R) (x:X) :=
  f(x)-(Pax_eval p x).

Lemma PMmodels_extensional : forall t f1 f2, PMmodels D t f1 -> (forall x, x ∈ D -> f1 x = f2 x) -> PMmodels D t f2.
Proof.
 intros t f1 f2 H H_ext x Hx.
 specialize (H _ Hx).
 stepl (Rabs (Pax_eval t.(polynomial) x - f1 x)); trivial.
 f_equal. rewrite H_ext. reflexivity. exact Hx.
Qed.


Lemma PMerror_nonneg : forall t f, PMmodels D t f -> 0<=F.injR t.(error).
Proof.
 intros t f Ht;
 destruct unit_dom_inhabited as [x Hx].
 apply Rle_trans with (Rabs (Pax_eval t.(polynomial) x - f x));[ apply Rabs_pos| apply Ht; auto with real].
Qed.

Definition PMzero : PolynomialModel BsI FltF :=
  {| polynomial :=nil;  error:=F.null |}.

Definition PMconstant c : PolynomialModel BsI FltF :=
  {| polynomial := (Izero, c) :: nil; error := F.null |}.

Definition PMerror_ball e : PolynomialModel BsI FltF :=
  {| polynomial := nil; error := e |}.

Lemma PMconstant_correct : forall a,
  PMmodels D (PMconstant a) (fun _ => F.injR a).
Proof.
  intros a.
  unfold PMmodels, PMconstant.
  simpl.
  intros x Hx.
  replace (F.injR F.null) with (0%R) by (unfold F.null; rewrite -> F.ninjr_spec; reflexivity).
  rewrite -> phi0_unit. rewrite -> Rplus_0_r.
  unfold Rminus. rewrite -> Rmult_1_r. rewrite -> Rplus_opp_r. rewrite -> Rabs_R0. apply Req_le. exact eq_refl.
Qed.


Lemma PMnorm_correct : forall t f,
  PMmodels D t f -> forall x, x ∈ D -> Rabs (f x) <= F.injR (PMnorm t).
Proof.
  intros t f H x Hx.
  destruct t as [p e].
  unfold PMmodels in H.
  unfold PMnorm.
  simpl in *.
  apply Rle_trans with (F.injR (Pnorm p) + F.injR e).
  apply Rle_trans with (Rabs (Pax_eval p x) + F.injR e).
  - specialize (H x Hx).
    set (px := Pax_eval p x).
    replace (f x) with (px + (f x - px)).
    apply Rle_trans with (Rabs px + Rabs (f x - px)).
    apply Rabs_triang.
    apply Rplus_le_compat_l.
    rewrite -> Rabs_minus_sym.
    exact H.
    field.
  - apply Rplus_le_compat_r.
    apply (Pnorm_correct unit_dom). exact Hx.
  - apply F.add_up_le_spec.
Qed.


Definition PMtail (t : PolynomialModel BsI FltF) : PolynomialModel BsI FltF := 
  match t with
  | {| polynomial := nil; error :=e |} => 
        Build_PolynomialModel BsI FltF nil F.null
  | {| polynomial := t0 :: p1; error :=e |} =>
        Build_PolynomialModel BsI FltF p1 e
  end.


Theorem PMtail_correct:forall t f, PMmodels D t f -> forall i0 c0 p,
  t.(polynomial) = (i0,c0) :: p -> PMmodels D (PMtail t) (fun x=>f(x)- (F.injR c0)*(phi i0 x)).
Proof.
  intros [[|(i0,c0) p] e] f H_t i c l hyp.
  discriminate hyp.

  unfold PMmodels in *; simpl in *.
  intros x Hx.
  specialize (H_t _ Hx); inversion hyp; subst i0; subst c0; subst p;
  stepl (Rabs (F.injR c * (phi i x) + Pax_eval l x - f x)); trivial; f_equal. ring.
Qed.




Fixpoint Peval
  (p : list (I * F)) (x : (Ordinal n) -> @Bounds F FltF) : @Bounds F FltF :=
    match p with
    | nil => bounds F.null F.null
    | t0 :: p1 => let c := bounds (snd t0) (snd t0) in
                    let y := Bphi (fst t0) x in
                      Bnds.add (Bnds.mul c y) (Peval p1 x)
    end.

Lemma Peval_nil : forall x, Peval nil x = bounds F.null F.null.
Proof. intros. simpl. trivial. Qed.

Lemma Peval_cons : forall t0 p1 x, Peval (t0::p1) x =
  Bnds.add (Bnds.mul (bounds (snd t0) (snd t0)) (Bphi (fst t0) x)) (Peval p1 x).
Proof. intros. simpl. trivial. Qed.


Lemma Peval_correct :
  forall p x y, Bmodels x y -> Bnds.models (Peval p x) (Pax_eval p y).
Proof.
  intros p x y H.
  induction p as [|a0 p1 IHp].
  - simpl. unfold F.null.
    rewrite -> F.ninjr_spec.
    split; apply Rle_refl.
  - rewrite -> Peval_cons, Pax_eval_cons.
    1: apply Bnds.add_correct.
    1: apply Bnds.mul_correct.
    2: apply Bphi_correct.
    -- unfold Bnds.models. split; apply Rle_refl.
    -- exact H.
    -- exact IHp.
Qed.


Definition PMeval (t : PolynomialModel BsI FltF) (x : (Ordinal n) -> Bounds F) : Bounds F :=
  Bnds.add
    (Peval t.(polynomial) x)
    (bounds (F.neg t.(error)) (t.(error))).

Theorem PMeval_correct : forall t f x y, y ∈ D ->
  PMmodels D t f -> Bmodels x y -> Bnds.models (PMeval t x) (f y).
Proof.
  intros t f x y Hy.
  destruct t as [p e].
  unfold PMmodels.
  unfold PMeval.
  simpl.
  set (g:=Pax_eval p).
  intros Hmt Hmx.
  specialize (Hmt y Hy).
  replace (f y) with (g y + (f y - g y)) by ring.
  apply Bnds.add_correct.
  - apply Peval_correct.
    exact Hmx.
  - unfold Bnds.models.
    rewrite -> F.neg_exact_spec.
    apply Rabs_ivl.
    rewrite -> Rabs_minus_sym.
    exact Hmt.
Qed.

Close Scope R_scope.

End Polynomial_Models.

Section F1eval.

Context `{F : Type} `{FltF : Float F}.

Lemma Nltb_lt_spec : forall n1 n2 : N, ( (n1 <? n2) = true <-> n1 < n2 )%N.
Proof. intros n1 n2; exact (N.ltb_lt n1 n2). Qed.

Lemma Nlt_eq_lt_dec : forall n1 n2 : N, ( {n1 < n2} + {n1 = n2} + {n2 < n1} )%N.
Proof. 
  intros n1 n2. remember (n1 <? n2)%N as b12; remember (n2 <? n1)%N as b21.
  apply eq_sym in Heqb12; apply eq_sym in Heqb21.
  destruct b12. 2: destruct b21.
  - left; left. apply N.ltb_lt. exact Heqb12.
  - right. apply N.ltb_lt. exact Heqb21.
  - left; right. 
    apply N.ltb_nlt in Heqb12; apply N.le_ngt in Heqb12.
    apply N.ltb_nlt in Heqb21; apply N.le_ngt in Heqb21.
    now apply N.le_antisymm.
Qed.

Lemma RpowN_abs_le_1 : forall (x : R) (n : N), Rabs x <= 1 -> Rabs (RpowN x n) <= 1.
Proof. intros x n H. unfold RpowN. apply Rabs_pow_le_1. exact H. Qed.

Lemma RpowN_add : forall (x : R) (n1 n2 : N), RpowN x (n1+n2)%N = RpowN x n1 * RpowN x n2.
Proof. intros x n1 n2. unfold RpowN. rewrite <- pow_add. f_equal. exact (N2Nat.inj_add n1 n2). Qed.

#[export]
Instance BsN : Basis N := {
  ltb := N.ltb;
  lt := N.lt;
  lt_eq_lt_dec := Nlt_eq_lt_dec;
  ltb_lt_spec := Nltb_lt_spec;
  lt_irrefl := N.lt_irrefl;
  lt_trans := N.lt_trans;
  add := N.add;
  add_lt_mono_l := N.add_lt_mono_l;
  X := R;
  phi := fun n x => RpowN x n;
  D := fun x => (Rabs x <= 1)%R;
  unit_dom := fun x n => RpowN_abs_le_1 n x;
  basis_add := fun n1 n2 x => RpowN_add x n1 n2
}.

Definition R1phi (n : N) (x : R) : R := RpowN x n.
Definition B1phi (n : N) (x : @Bounds F FltF) : @Bounds F FltF := Bnds.powN x n.
Definition B1models := Bnds.models.
Definition D1 : Ensemble R := fun x => Rabs x <= 1.
Theorem B1phi_correct : forall a x y, B1models x y -> B1models (B1phi a x) (R1phi a y).
Proof. intros a x y Hxy. apply Bnds.powN_correct. exact Hxy. Qed.

Fixpoint F1Peval
  (p : Polynomial BsN FltF) (x : @Bounds F FltF) : @Bounds F FltF :=
    match p with
    | nil => bounds F.null F.null
    | t0 :: p1 => let c := bounds (snd t0) (snd t0) in
                    let y := B1phi (fst t0) x in
                      Bnds.add (Bnds.mul c y) (F1Peval p1 x)
    end.

Lemma F1Peval_nil : forall x, F1Peval nil x = bounds F.null F.null.
Proof. intros. simpl. trivial. Qed.
Lemma F1Peval_cons : forall t0 p1 x, F1Peval (t0::p1) x =
  Bnds.add (Bnds.mul (bounds (snd t0) (snd t0)) (B1phi (fst t0) x)) (F1Peval p1 x).
Proof. intros. simpl. trivial. Qed.


Lemma F1Peval_correct :
  forall (p : Polynomial BsN FltF) (x : Bounds F) y, B1models x y -> Bnds.models (F1Peval p x) (Pax_eval p y).
Proof.
  intros p x y H.
  induction p as [|a0 p1 IHp].
  - simpl. unfold F.null.
    rewrite -> F.ninjr_spec.
    split; apply Rle_refl.
  - rewrite -> F1Peval_cons, Pax_eval_cons.
    1: apply Bnds.add_correct.
    1: apply Bnds.mul_correct.
    2: apply B1phi_correct.
    -- unfold Bnds.models. split; apply Rle_refl.
    -- exact H.
    -- exact IHp.
Qed.


Definition PM1eval (t : PolynomialModel BsN FltF) (x : Bounds F) : Bounds F :=
  Bnds.add
    (F1Peval t.(polynomial) x)
    (bounds (F.neg t.(error)) (t.(error))).

Theorem PM1eval_correct : forall t f x y, y ∈ D1 ->
  PMmodels D1 t f -> B1models x y -> Bnds.models (PM1eval t x) (f y).
Proof.
  intros t f x y Hy.
  destruct t as [p e].
  unfold PMmodels.
  unfold PMeval.
  simpl.
  set (g:=Pax_eval p).
  intros Hmt Hmx.
  specialize (Hmt y Hy).
  replace (f y) with (g y + (f y - g y)) by ring.
  apply Bnds.add_correct.
  - apply F1Peval_correct.
    exact Hmx.
  - unfold Bnds.models.
    rewrite -> F.neg_exact_spec.
    apply Rabs_ivl.
    rewrite -> Rabs_minus_sym.
    exact Hmt.
Qed.

End F1eval.




