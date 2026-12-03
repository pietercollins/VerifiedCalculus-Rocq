(******************************************************************************
 *  Algebra/Symbolic.v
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


From Stdlib Require Import Reals.
Require Import Algebras.

Module Univariate.

Inductive Polynomial {C : Type} : Type := 
  | Cnst : C -> @Polynomial C
  | Var : @Polynomial C
  | Add : @Polynomial C -> @Polynomial C -> @Polynomial C
  | Mul : @Polynomial C -> @Polynomial C -> @Polynomial C
.
Arguments Polynomial (C) : clear implicits.

Fixpoint apply {C A : Type} {AlgA : Algebra C A}
    (f : Polynomial C) (a : A) : A :=
  match f with
  | Cnst c => A.cnst c 
  | Var => a
  | Add f1' f2' => A.add (apply f1' a) (apply f2' a)
  | Mul f1' f2' => A.mul (apply f1' a) (apply f2' a)
  end.

End Univariate.


Module Multivariate.

Inductive Polynomial {C V : Type} : Type := 
  | Cnst : C -> @Polynomial C V 
  | Var : V -> @Polynomial C V
  | Add : @Polynomial C V -> @Polynomial C V -> @Polynomial C V
  | Mul : @Polynomial C V -> @Polynomial C V -> @Polynomial C V
.
Arguments Polynomial (C V) : clear implicits.

Fixpoint apply {A C V : Type} {AlgA : Algebra C A}
    (f : Polynomial C V) (a : V -> A) : A :=
  match f with
  | Cnst c => A.cnst c 
  | Var v => a v
  | Add f1' f2' => A.add (apply f1' a) (apply f2' a)
  | Mul f1' f2' => A.mul (apply f1' a) (apply f2' a)
  end.

End Multivariate.


Module Elementary.

Inductive Function {C V : Type} : Type := 
  | Cnst : C -> @Function C V 
  | Var : V -> @Function C V
  | Neg : @Function C V -> @Function C V
  | Add : @Function C V -> @Function C V -> @Function C V
  | Mul : @Function C V -> @Function C V -> @Function C V
  | Exp : @Function C V -> @Function C V
  | Log : @Function C V -> @Function C V
  | Sin : @Function C V -> @Function C V
  | Cos : @Function C V -> @Function C V
  | Atan : @Function C V -> @Function C V
.
Arguments Function (C V) : clear implicits.

Fixpoint apply {A C V : Type} {AlgA : Algebra C A} {EAlgA : ElementaryAlgebra C A AlgA}
    (f : Function C V) (a : V -> A) : A :=
  match f with
  | Cnst c => A.cnst c 
  | Var v => a v
  | Neg f' => A.neg (apply f' a)
  | Add f1' f2' => A.add (apply f1' a) (apply f2' a)
  | Mul f1' f2' => A.mul (apply f1' a) (apply f2' a)
  | Exp f' => A.exp (apply f' a)
  | Log f' => A.log (apply f' a)
  | Sin f' => A.sin (apply f' a)
  | Cos f' => A.cos (apply f' a)
  | Atan f' => A.atan (apply f' a)
  end.

End Elementary.

Abbreviation ElementaryFunction := Elementary.Function.
