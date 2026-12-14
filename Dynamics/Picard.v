(******************************************************************************
 *  Dynamics/Picard.v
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

From Stdlib Require Import Reals.Cauchy.ConstructiveCauchyReals.
From Stdlib Require Import NArith.
From Stdlib Require Import QArith.
From Stdlib Require Import Lia.
Abbreviation CR := CReal.

Require Import FixedDyadic.
Require Import Floats.
Require Import FixedDyadicFloat.
Require Import Ball.

Require Import Algebras.
Require Import RealAddenda.
Require Import FunctionAlgebras.

Require Import PolynomialModels.
Require Import PolynomialModelAdd.
Require Import PolynomialModelSubtract.
Require Import PolynomialModelMonomialScale.
Require Import PolynomialModelMultiply.
Require Import PolynomialModelUnivariateAntiderivative.

Definition Fsqr {F} {FltF : Float F} (r : Rounding) (x : F) := F.mul r x x.

Definition Bsqr {F} {Flt : Float F} (x : Bounds F) :=
  match x with | bounds l u =>
   if (F.leb F.null l) then bounds  (Fsqr down l) (Fsqr up u)
  else if (F.leb u F.null) then bounds (Fsqr down u) (Fsqr up l)
  else bounds (F.null) (F.max (Fsqr up l) (Fsqr up u)) end.

Fixpoint Bpow_N_positive {F} {Flt : Float F} (x : Bounds F) (n : positive) :=
  match n with
    | xI m => Bnds.mul x (Bsqr (Bpow_N_positive x m))
    | xO m => Bsqr (Bpow_N_positive x m)
    | xH => x
  end.

Definition Bpow_N {F : Type} {FltF : Float F} (x : Bounds F) (n : N) : Bounds F :=
  match n with
  | N0 => bounds F.unit F.unit
  | Npos m => Bpow_N_positive x m
  end.


Definition precision := 8%nat.
Definition F := FixedDyadic 8.
Definition FltF := FixedDyadic_Float 8.

Definition phi := fun (i : N) (x : R) => RpowN x i.
Definition Bphi := fun (i : N) (x : Bounds F) => Bpow_N x i.

(* FIXME *)
Definition CR_to_Ball : CR -> Ball F := fun _ => ball F.unit F.null.


Definition FPolynomialModel := @PolynomialModel N R phi F FltF.

Search N.ltb true.

Abbreviation Nltb := N.ltb.
Definition Nlt := fun n1 n2 => N.ltb n1 n2 = true.

Lemma Nlt_eq_lt_dec : forall n1 n2 : N, {Nlt n1 n2} + {eq n1 n2} + {Nlt n2 n1}.
Proof.
  intros n1 n2. 
  remember (N.ltb n1 n2) as b12; apply eq_sym in Heqb12.
  destruct b12.
  - apply inleft. apply left. exact Heqb12.
  - remember (N.ltb n2 n1) as b21; apply eq_sym in Heqb21.
    destruct b21.
    -- apply inright. exact Heqb21.
    -- apply inleft. apply right. 
       apply N.le_antisymm.
       now apply N.ltb_ge.
       now apply N.ltb_ge.
Qed.

Definition CR_to_PM (r : CR) : FPolynomialModel :=
  let bl := CR_to_Ball r in match bl with ball v e => @PMadd N Nltb Nlt_eq_lt_dec R phi F FltF (PMconstant v) (PMerror_ball e) end.

Instance FPolynomialModel_Algebra : Algebra CR FPolynomialModel := {
  cnst := CR_to_PM;
  add := @PMadd N Nltb Nlt_eq_lt_dec R phi F FltF;
  mul := @PMmul N Nltb Nlt_eq_lt_dec N.add R phi F FltF;
}.

Transparent precision.
Transparent FixedDyadic_Float.

Example three := PMconstant (F.of_nat 3) : FPolynomialModel.
Compute three.
Example Wtwo : FixedDyadic precision := W.of_nat precision 2.
Compute Wtwo.
Example Fnegone : F := F.neg (F.of_nat 1).
Example Fzero : F := F.of_nat 0.
Example Fone : F := F.of_nat 1.
Example Ftwo : F := F.of_nat 2.
Example Fthree : F := F.of_nat 3.
Compute Ftwo.
Example Btwo : Bounds F := bounds Ftwo Ftwo.
Example Btwothree : Bounds F := bounds Ftwo Fthree.
Compute Btwothree.
Example two_univec : Vec 1 (Bounds F) := fun _ => Btwo.

Example two_plus_x_minus_sqr_x := (0%N,Ftwo)::(1%N,Fone)::(2%N,Fnegone)::nil : list (N*F).

Fixpoint UFPeval_approx (p : list (N*F)) (x : F) : F :=
  match p with 
  | nil => F.null 
  | (a,c)::q => F.add near (F.mul near c (F.powN near x a)) (UFPeval_approx q x) 
  end.

Fixpoint UFPeval_bounds (p : list (N*F)) (x : Bounds F) : Bounds F :=
  match p with 
  | nil => bounds F.null F.null 
  | (a,c)::q => Bnds.add (Bnds.mul (bounds c c) (Bpow_N x a)) (UFPeval_bounds q x) 
  end.

Definition BtoQ (x : Bounds F) : Q*Q := 
  (Qred (F.injQ (Bnds.lower x)), Qred (F.injQ (Bnds.upper x))).
  
Compute Qred (F.injQ (UFPeval_approx two_plus_x_minus_sqr_x Ftwo)).
Compute Qred (F.injQ (UFPeval_approx two_plus_x_minus_sqr_x Fthree)).
Compute BtoQ (UFPeval_bounds two_plus_x_minus_sqr_x Btwothree).

Example Ptwo_plus_x_minus_sqr_x : Polynomial Nltb phi F := two_plus_x_minus_sqr_x.
Compute BtoQ (F1Peval two_plus_x_minus_sqr_x Btwothree).
Example PMtwo_plus_x_minus_sqr_x : @PolynomialModel N R Nltb R1phi F FltF := 
  Build_PolynomialModel N R Nltb R1phi F FltF two_plus_x_minus_sqr_x Fzero.
Compute BtoQ (PM1eval PMtwo_plus_x_minus_sqr_x Btwothree).
Compute PMtwo_plus_x_minus_sqr_x.

Check Padd_approx.
Check @Padd_approx N Nltb F FltF.
Compute @Padd_approx N Nltb F FltF Ptwo_plus_x_minus_sqr_x Ptwo_plus_x_minus_sqr_x.
Compute @Padd_approx N Nltb _ _ Ptwo_plus_x_minus_sqr_x Ptwo_plus_x_minus_sqr_x.

Compute @PMadd _ Nltb _ _ _ _ PMtwo_plus_x_minus_sqr_x PMtwo_plus_x_minus_sqr_x.
Compute PMadd PMtwo_plus_x_minus_sqr_x PMtwo_plus_x_minus_sqr_x.
Compute PMsub PMtwo_plus_x_minus_sqr_x PMtwo_plus_x_minus_sqr_x.
Compute PMscal Fthree PMtwo_plus_x_minus_sqr_x.

Compute BtoQ (PM1eval (PMadd PMtwo_plus_x_minus_sqr_x PMtwo_plus_x_minus_sqr_x) Btwothree).

Compute Pmonomial_scale (3%N) two_plus_x_minus_sqr_x.
Compute PMmonomial_scale (3%N) PMtwo_plus_x_minus_sqr_x.

Compute PMantiderivative PMtwo_plus_x_minus_sqr_x.

Compute @Pmul N Nltb N.add R R1phi F FltF two_plus_x_minus_sqr_x two_plus_x_minus_sqr_x.
Compute @PMmul N Nltb N.add R R1phi F FltF PMtwo_plus_x_minus_sqr_x PMtwo_plus_x_minus_sqr_x.

Compute @PMmul _ _ N.add _ _ _ _ PMtwo_plus_x_minus_sqr_x PMtwo_plus_x_minus_sqr_x.


(*
Example three_at_two : Bounds F := @PMeval N F FltF R phi 1 three two_univec.
Check three_at_two.
Eval native_compute in three_at_two.

Example p := Univariate.Mul (Univariate.Add (Univariate.Cnst (2:CR)) Univariate.Var) (Univariate.Var).


Example p_three := Univariate.apply p three.
Check p_three.
Compute p_three.

*)