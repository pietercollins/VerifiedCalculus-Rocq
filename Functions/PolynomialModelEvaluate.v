(******************************************************************************
 *  Functions/PolynomialModelEvaluate.v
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
Require Import Words.

Require Import PolynomialBases.
Require Import PolynomialModel.
Require Import Bounds.

Class Validated (T : Type) := {
  V :> Type;
  models : V -> T -> Prop;
}.


Class ValidatedFunctionCalculus {I : Type} (BsI : Basis I) (ValX : Validated (@I.X I BsI)) (ValY : Validated R) {F : Type} (FltF : Float F) := {
  X := @I.X I BsI;
  Y := R;
  D := @I.D I BsI;
  VX := @V X ValX;
  VY := @V Y ValY;
  phi := @I.phi I BsI;
  Vphi : I -> VX -> VY;
  Vcnst : F -> VY;
  Vadd : VY -> VY -> VY;
  Vmul : VY -> VY -> VY;
  Verr : F -> VY;
  cnst_correct : forall c : F, models (Vcnst c) (F.injR c);
  add_correct : forall (vy1 vy2 : VY) (y1 y2 : Y),
    models vy1 y1 -> models vy2 y2 -> models (Vadd vy1 vy2) (y1 + y2);
  mul_correct : forall (vy1 vy2 : VY) (y1 y2 : Y),
    models vy1 y1 -> models vy2 y2 -> models (Vmul vy1 vy2) (y1 * y2);
  err_correct : forall e : F, forall y : Y, Rabs y <= F.injR e -> models (Verr e) y;
  phi_correct : forall i x r, r ∈ D -> models x r -> models (Vphi i x) (phi i r);
}.


Section Evaluate_section.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation Y := R.
Abbreviation D := I.D.

Context `{ValX : Validated X} `{ValY : Validated Y}.
Context `{Calc : @ValidatedFunctionCalculus I BsI ValX ValY F FltF}.

Fixpoint Peval 
  (p : list (I * F)) (x : VX) : VY :=
    match p with
    | nil => Vcnst F.null
    | t0 :: p1 => let c := Vcnst (snd t0) in
                    let y := Vphi (fst t0) x in
                      Vadd (Vmul c y) (Peval p1 x)
    end.

Lemma Peval_nil : forall x, Peval nil x = Vcnst F.null.
Proof. intros. simpl. trivial. Qed.

Lemma Peval_cons : forall t0 p1 x, Peval (t0::p1) x =
  Vadd (Vmul (Vcnst (snd t0)) (Vphi (fst t0) x)) (Peval p1 x).
Proof. intros. simpl. trivial. Qed.


Lemma Peval_correct :
  forall p x y, y ∈ D -> models x y -> models (Peval p x) (Pax_eval p y).
Proof.
  intros p x y Hd H.
  induction p as [|a0 p1 IHp].
  - simpl. unfold F.null.
    replace 0 with (F.injR (F.of_nat 0))
      by now apply F.ninjr_spec. 
    now apply cnst_correct.
  - rewrite -> Peval_cons, Pax_eval_cons.
    apply add_correct.
    -- apply mul_correct.
       --- now apply cnst_correct.
       --- apply phi_correct. exact Hd. exact H.
    -- exact IHp.
Qed.


Definition PMeval (t : PolynomialModel BsI FltF) (x : VX) : VY :=
  Vadd (Peval t.(polynomial) x) (Verr (t.(error))).

Theorem PMeval_correct : forall t f x y, y ∈ D ->
  PMmodels D t f -> models x y -> models (PMeval t x) (f y).
Proof.
  intros t f x y Hd Hf Hx.
  destruct t as [p e].
  unfold PMmodels.
  unfold PMeval.
  simpl.
  set (g:=Pax_eval p).
  replace (f y) with (g y + (f y - g y)) by ring.
  apply add_correct.
  - apply Peval_correct. exact Hd. exact Hx.
  - apply err_correct.
    unfold PMmodels in Hf.
    specialize (Hf y Hd).
    simpl in Hf.
    rewrite -> Rabs_minus_sym.
    exact Hf.
Qed.

Close Scope R_scope.

End Evaluate_section.



Module F1eval.

Section F1eval_section.

Context `{F : Type} `{FltF : Float F}.

Import RBasis.

Instance ValBndsF : Validated R := {
  V := Bounds F;
  models := Bnds.models;
}.

#[refine]
Instance F1Calculus : ValidatedFunctionCalculus BsN ValBndsF ValBndsF FltF := {
  Vphi := fun n x => Bnds.powN x n;
  Vcnst := fun c => Bnds.bounds c c;
  Vadd := Bnds.add;
  Vmul := Bnds.mul;
  Verr := fun e => bounds (F.neg e) (e);
  add_correct := Bnds.add_correct;
  mul_correct := Bnds.mul_correct;
}.
Proof.
  - intro c. unfold models; simpl. split; now apply Rle_refl. 
  - intros e y H. unfold models; simpl. rewrite -> F.neg_exact_spec. now apply Rabs_ivl.
  - intros i vx x Hx Hvx. unfold phi; simpl. apply Bnds.powN_correct. exact Hvx.
Defined.


Definition PM1eval (vf : PolynomialModel BsN FltF) (vx : Bounds F) : Bounds F :=
  PMeval vf vx.

Theorem PM1eval_correct : forall (vf : PolynomialModel BsN FltF) f (vx : Bounds F) x, x ∈ D ->
  PMmodels D vf f -> models vx x -> models (PM1eval vf vx) (f x).
Proof. intros vf f vx x Hd Hf Hx. now apply PMeval_correct. Qed. 

End F1eval_section.
End F1eval.




Module Fneval.

Section Fneval_section.

Abbreviation MultiIndex := MultiIndex.MultiIndex.
Abbreviation Vec := MultiIndex.Vec.

Abbreviation multinomial := MultiIndex.multinomial.

Context `{F : Type} `{FltF : Float F}.

Fixpoint Vmultinomial {n : nat} : (MultiIndex n) -> (Vec n (Bounds F)) -> (Bounds F) := 
  match n with
  | O => fun _ _ => bounds F.unit F.unit
  | S n =>
      let i0 : Ordinal (S n) := ord 0 (Nat.lt_0_succ n) in
      fun a x => Bnds.mul (Bnds.powN (x i0) (a i0)) (@Vmultinomial n (Wrd.shift a) (Wrd.shift x))
  end.

Lemma Vmultinomial_succ {n : nat} (a : MultiIndex (S n)) (x : Vec (S n) (Bounds F)) : 
  Vmultinomial a x = 
    let i0 : Ordinal (S n) := ord O (Nat.lt_0_succ n) in
      Bnds.mul (Bnds.powN (x i0) (a i0)) (@Vmultinomial n (Wrd.shift a) (Wrd.shift x)).
Proof. trivial. Qed.


Lemma Vmultinomial_correct {n : nat} (a : MultiIndex n) (vx : Vec n (Bounds F)) (x : Vec n R) : 
  (forall i, Bnds.models (vx i) (x i)) -> Bnds.models (Vmultinomial a vx) (multinomial a x).
Proof. 
  induction n.
  intros Hx.
  - unfold Vmultinomial, multinomial. unfold Bnds.models.
    replace 1 with (F.injR F.unit). split; now apply Rle_refl.
    unfold F.unit; now rewrite -> F.ninjr_spec.
  - intros Hx. rewrite -> Vmultinomial_succ, MultiIndex.multinomial_succ.
    set (i0 := ord O (Nat.lt_0_succ n)); simpl.
    apply Bnds.mul_correct.
    -- apply Bnds.powN_correct.
       exact (Hx i0).
    -- apply IHn. unfold Wrd.shift. intro i. exact (Hx (Ord.succ i)).
Qed.


Import RnBasis.

Context `{n : nat}.

Instance ValBndsF : Validated R := {
  V := Bounds F;
  models := Bnds.models;
}.

Instance ValBndsFn : Validated (Vec n R) := {
  V := Vec n (Bounds F);
  models := fun vx x => forall k, Bnds.models (vx k) (x k);
}.

#[refine]
Instance FnCalculus : ValidatedFunctionCalculus BsNn ValBndsFn ValBndsF FltF := {
  Vphi := Vmultinomial;
  Vcnst := fun c => Bnds.bounds c c;
  Vadd := Bnds.add;
  Vmul := Bnds.mul;
  Verr := fun e => bounds (F.neg e) (e);
  add_correct := Bnds.add_correct;
  mul_correct := Bnds.mul_correct;
}.
Proof.
  - intro c. unfold models; simpl. split; now apply Rle_refl. 
  - intros e y H. unfold models; simpl. rewrite -> F.neg_exact_spec. now apply Rabs_ivl.
  - intros i vx x Hx Hvx. unfold phi; simpl. apply Vmultinomial_correct. exact Hvx.
Defined.

Abbreviation Dn := FnCalculus.(D).
Abbreviation VR := FnCalculus.(VY).

Definition PMn_eval (vf : PolynomialModel BsNn FltF) (vx : (Vec n (Bounds F))) : Bounds F :=
  PMeval vf (vx : FnCalculus.(VX)).

Theorem PMn_eval_correct : 
  forall (vf : PolynomialModel BsNn FltF) (f : Vec n R -> R) (vx : Vec n (Bounds F)) (x : Vec n R), x ∈ Dn ->
    PMmodels D vf f -> models vx x -> models (PMn_eval vf vx : VR) (f x).
Proof. intros vf f vx x Hd Hf Hx. now apply PMeval_correct. Qed.


End Fneval_section.

End Fneval.
