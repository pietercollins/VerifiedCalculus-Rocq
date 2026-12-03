(******************************************************************************
 *  Algebra/Algebras.v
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

Module A.

(* A is a unital algebra over a scalar constant type C. *)
Class Algebra {C A : Type} := {
  cnst : C -> A;
  add : A -> A -> A;
  mul : A -> A -> A;
}.
Arguments Algebra (C A) : clear implicits.

Instance Inject_Algebra {B C A} ( inj : B -> C ) (alg : Algebra C A) : Algebra B A := 
{
  cnst := fun (b: B) => @cnst C A alg (inj b);
  add := @add C A alg;
  mul := @mul C A alg;
}.

Class ElementaryAlgebra {C A : Type} {AlgA : Algebra C A} := {
  neg : A -> A;
  exp : A -> A;
  log : A -> A;
  sin : A -> A;
  cos : A -> A;
  atan : A -> A;
}.
Arguments ElementaryAlgebra (C A) : clear implicits.

End A.

Abbreviation Algebra := A.Algebra.

Abbreviation ElementaryAlgebra := A.ElementaryAlgebra.

Global Instance Real_Algebra : 
  Algebra R R :=
{
  cnst := fun c => c;
  add := Rplus;
  mul := Rmult;
}.

Global Instance Real_ElementaryAlgebra : 
  ElementaryAlgebra R R Real_Algebra :=
{
  
  neg := Ropp;
  exp := exp;
  log := ln;
  sin := sin;
  cos := cos;
  atan := atan;
}.





