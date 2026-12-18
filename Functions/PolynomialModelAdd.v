(******************************************************************************
 *  Functions/PolynomialModelsAdd.v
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
From Stdlib Require Import List.
From Stdlib Require Import Sets.Relations_1.

From Stdlib Require Import Reals.
From Stdlib Require Import Recdef.
From Stdlib Require Import Lia.
From Stdlib Require Import Lra.
From Stdlib Require Import Ring.
From Stdlib Require Import Arith.Compare_dec.

Require Import Numbers.Floats.
Require Import PolynomialModel.

Module F.
Definition add_err_up {F} {_ : Float F} x1 x2 := F.div2 up (F.sub up (F.add up x1 x2) (F.add down x1 x2)).
End F.

Module P.
Import PolynomialModel.P.

Section PolynomialAdd_section.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Open Scope I_scope.
Delimit Scope I_scope with I.
Infix "<" := I.lt.
Infix "<?" := I.ltb (at level 70, no associativity).

Function add_approx_match' (p1p2 : list (I*F) * list (I*F))
   {measure (fun p1p2=> (length (fst p1p2) + length (snd p1p2)))%nat p1p2} : list (I*F) :=
  match p1p2 with
  | (nil, nil) => nil
  | (nil, a2::p2') => a2 :: p2'
  | (a1::p1', nil) => a1 :: p1'
  | (a1::p1', a2::p2') =>
    match I.lt_eq_lt_dec (fst a1) (fst a2) with
    | inleft (left _) => (fst a1, snd a1) :: add_approx_match' (p1', a2::p2')
    | inleft (right _) => (fst a1, F.add_near (snd a1) (snd a2)) :: add_approx_match' (p1', p2')
    | inright _ => (fst a2, snd a2) :: add_approx_match' (a1::p1', p2')
    end
  end.
Proof.
  intros; simpl; lia.
  intros; simpl; lia.
  intros; simpl; lia.
Qed.
Definition add_approx_match p1 p2 : list (I*F) := add_approx_match' (p1,p2).

Definition merge (a1 a2 : I*F) (p1 p2 : list (I*F)) : (I*F)*(list (I*F) * list (I*F)) :=
      if I.ltb (fst a1) (fst a2) then ( (fst a1, snd a1) , (p1, a2::p2) )
      else if I.ltb (fst a2) (fst a1) then ( (fst a2, snd a2) , (a1::p1, p2) )
      else ( (fst a1, F.add_near (snd a1) (snd a2)) , (p1, p2) ).

Function add_approx' (p1p2 : list (I*F) * list (I*F))
    {measure (fun p1p2=> (length (fst p1p2) + length (snd p1p2)))%nat p1p2} : list (I*F) :=
  match p1p2 with
  | (nil, nil) => nil
  | (nil, a2::p2') => a2 :: p2'
  | (a1::p1', nil) => a1 :: p1'
  | (a1::p1', a2::p2') =>
      if I.ltb (fst a1) (fst a2) then (fst a1, snd a1) :: add_approx' (p1', a2::p2')
      else if I.ltb (fst a2) (fst a1) then (fst a2, snd a2) :: add_approx' (a1::p1', p2') 
      else (fst a1, F.add_near (snd a1) (snd a2)) :: add_approx' (p1', p2')
  end.
Proof.
  intros; simpl; lia.
  intros; simpl; lia.
  intros; simpl; lia.
Defined.

Definition add_approx p1 p2 : list (I*F) := add_approx' (p1,p2).


Lemma add_approx_eq_nil_l : forall p2, add_approx nil p2 = p2.
Proof.
  intros p2; unfold add_approx; rewrite add_approx'_equation; destruct p2; trivial.
Qed.

Lemma add_approx_eq_nil_r: forall p1, add_approx p1 nil = p1.
Proof.
  intros p1; unfold add_approx; rewrite add_approx'_equation; destruct p1; trivial.
Qed.

Lemma add_approx_eq_cons_cons: forall t1 p1 t2 p2,
  add_approx (t1::p1) (t2::p2) =
    match I.lt_eq_lt_dec (fst t1) (fst t2) with
    | inleft (left _) => (fst t1, snd t1) :: add_approx p1 (t2::p2)
    | inleft (right _) => (fst t1, F.add_near (snd t1) (snd t2)) :: add_approx p1 p2
    | inright _ => (fst t2, snd t2) :: add_approx (t1::p1) p2
    end.
Proof.
  intros (a1,c1) p1 (a2,c2) p2.
  unfold add_approx; rewrite add_approx'_equation; simpl.
  destruct (I.lt_eq_lt_dec a1 a2). destruct s.
  - replace (a1 <? a2) with true. reflexivity.
    apply eq_sym; now apply I.ltb_lt_spec.
  - replace (a1 <? a2) with false. replace (a2 <? a1) with false. reflexivity.
    apply eq_sym. apply I.ltb_nlt_spec. rewrite -> e. intro H. contradiction (I.lt_irrefl _ H).
    apply eq_sym. apply I.ltb_nlt_spec. rewrite -> e. intro H. contradiction (I.lt_irrefl _ H).
  - replace (a1 <? a2) with false. replace (a2 <? a1) with true. reflexivity.
    apply eq_sym; now apply I.ltb_lt_spec.
    apply eq_sym. apply I.ltb_nlt_spec. now apply I.lt_asymm.
Qed.



Lemma add_sorted: forall p1 p2,
  I.is_sorted_fst p1 -> I.is_sorted_fst p2 -> I.is_sorted_fst (add_approx p1 p2).
Proof.
  induction p1 as [|a1 p].
    (* nil , _ *)
    intros p2 H_ap1 H_ap2; rewrite add_approx_eq_nil_l; assumption.
    (* a1 :: p , _ *)
    induction p2 as [|b1 q]; intros H_ap H_bq.
      (* a1 :: p , nil *)
      rewrite add_approx_eq_nil_r; assumption.
      (* a1 :: p , b1 : q *)
      assert (H_p:I.is_sorted_fst p); [apply is_sorted_fst_cons_tail with a1; exact H_ap|].
      assert (H_q:I.is_sorted_fst q); [apply is_sorted_fst_cons_tail with b1; exact H_bq|].
      rewrite add_approx_eq_cons_cons.
      destruct (I.lt_eq_lt_dec (fst a1) (fst b1)) as [[Hlt | Heq] | Hlt].
        (* 1 *)
        assert (hyp:I.is_sorted_fst (add_approx p (b1 :: q))); [apply IHp; assumption|].
        destruct p as  [|a2 p'].
          (* a1 :: nil , b1 :: q *)
          rewrite add_approx_eq_nil_l; apply (is_sorted_fst_cons (fst a1,snd a1) (b1 :: q) b1); trivial.
          (* a1 :: a2 :: p1' , b1 :: q *)
          assert (H_a12: (fst a1<fst a2)%I); [inversion H_ap; injection H1; intros H_tmp; subst a2; assumption|].
          revert hyp.
          rewrite add_approx_eq_cons_cons.
          destruct (I.lt_eq_lt_dec (fst a2) (fst b1)) as [[Hlt' | Heq'] | Hlt']; intros hyp.
            apply (is_sorted_fst_cons (fst a1,snd a1)
                        ((fst a2, snd a2) :: add_approx p' (b1 :: q))
                        (fst a2, snd a2) ); simpl; trivial.
            apply (is_sorted_fst_cons (fst a1,snd a1)
                            ((fst a2, F.add_near (snd a2) (snd b1)):: add_approx p' q)
                            (fst a2, F.add_near (snd a2) (snd b1))); simpl; trivial.
            apply (is_sorted_fst_cons (fst a1,snd a1)
                            ((fst b1, snd b1) :: add_approx (a2 :: p') q)
                            (fst b1, snd b1)); simpl; trivial.
        (* 2 *)
        assert (hyp:I.is_sorted_fst (add_approx p q)); [apply IHp; assumption|].
        destruct p as  [|a2 p']; destruct q as [|b2 q'].
          (* a1 :: nil , b1 :: nil *)
          rewrite add_approx_eq_nil_l; apply is_sorted_fst_one.
          (* a1 :: nil , b1 :: b2 :: q' *)
          assert (H_b12: (fst b1<fst b2)%I); [inversion H_bq; injection H1; intros H_tmp; subst b2; assumption|].
          assert (H_a1_b2: (fst a1<fst b2)%I); [rewrite Heq; assumption|].
          rewrite add_approx_eq_nil_l; apply (is_sorted_fst_cons (fst a1, F.add_near (snd a1) (snd b1)) (b2 :: q') b2); trivial.
          (* a1 :: a2 :: p' , b1 :: nil *)
          assert (H_a12: (fst a1<fst a2)%I); [inversion H_ap; injection H1; intros H_tmp; subst a2; assumption|].
          rewrite add_approx_eq_nil_r; apply (is_sorted_fst_cons (fst a1,F.add_near (snd a1) (snd b1)) (a2 :: p') a2); trivial.
          (* a1 :: a2 :: p' , b1 :: b2 :: q' *)
          assert (H_a12: (fst a1<fst a2)%I); [inversion H_ap; injection H1; intros H_tmp; subst a2; assumption|].
          assert (H_b12: (fst b1<fst b2)%I); [inversion H_bq; injection H1; intros H_tmp; subst b2; assumption|].
          assert (H_a1_b2: (fst a1<fst b2)%I); [rewrite Heq; assumption|].
          revert hyp.
          rewrite add_approx_eq_cons_cons.
          destruct (I.lt_eq_lt_dec (fst a2) (fst b2)) as [[Hlt' | Heq'] | Hlt']; intros hyp.
            apply (is_sorted_fst_cons (fst a1,F.add_near (snd a1) (snd b1))
                        ((fst a2, snd a2) :: add_approx p' (b2 :: q'))
                        (fst a2, snd a2) ); simpl; trivial.
            apply (is_sorted_fst_cons (fst a1,F.add_near (snd a1) (snd b1))
                            ((fst a2, F.add_near (snd a2) (snd b2)):: add_approx p' q')
                            (fst a2, F.add_near (snd a2) (snd b2))); simpl; trivial.
            apply (is_sorted_fst_cons (fst a1, F.add_near (snd a1) (snd b1))
                            ((fst b2, snd b2) :: add_approx (a2 :: p') q')
                            (fst b2, snd b2)); simpl; trivial.
        (* 3 *)
        assert (hyp:I.is_sorted_fst (add_approx (a1 :: p) q)); [apply IHq; assumption|].
        destruct q as  [|b2 q'].
          (* a1 :: p , b1 :: nil *)
          rewrite add_approx_eq_nil_r; apply (is_sorted_fst_cons (fst b1,snd b1) (a1 :: p) a1); trivial.
          (* a1 :: p , b1 :: b2 :: q' *)
          assert (H_b12: (fst b1<fst b2)%I); [inversion H_bq; injection H1; intros H_tmp; subst b2; assumption|].
          revert hyp.
          rewrite add_approx_eq_cons_cons.
          destruct (I.lt_eq_lt_dec (fst a1) (fst b2)) as [[Hlt' | Heq'] | Hlt']; intros hyp.
            apply (is_sorted_fst_cons (fst b1,snd b1)
                        ((fst a1, snd a1) :: add_approx p (b2 :: q'))
                        (fst a1, snd a1) ); simpl; trivial.
            apply (is_sorted_fst_cons (fst b1,snd b1)
                            ((fst a1, F.add_near (snd a1) (snd b2)):: add_approx p q')
                            (fst a1, F.add_near (snd a1) (snd b2))); simpl; trivial.
            apply (is_sorted_fst_cons (fst b1,snd b1)
                            ((fst b2, snd b2) :: add_approx (a1 :: p) q')
                            (fst b2, snd b2)); simpl; trivial.
Qed.


Definition add_error_term (a1 a2 : I * F) :=
  F.div2_up (F.sub_up (F.add_up (snd a1) (snd a2)) (F.add_down (snd a1) (snd a2))).

Function add_error_match' (p1p2 : list (I*F) * list (I*F))
   {measure (fun l1l2 => (length (fst l1l2) + length (snd l1l2)))%nat} : F :=
         match p1p2 with
         | (nil, nil) => F.null
         | (nil, a2 :: p2') => F.null
         | (a1 :: p1', nil) => F.null
         | (a1 :: p1' , a2 :: p2') =>
                 match I.lt_eq_lt_dec (fst a1) (fst a2) with
                 | inleft (left _) => add_error_match' (p1', a2::p2')
                 | inleft (right _) => F.add up (add_error_term a1 a2) (add_error_match' (p1',p2'))
                 | inright _ => add_error_match' (a1::p1', p2')
                 end
         end.
Proof.
  intros; simpl; lia.
  intros; simpl; lia.
  intros; simpl; lia.
Defined.

Definition add_error_match p1 p2 : F := add_error_match' (p1,p2).

Function add_error' (p1p2 : list (I*F) * list (I*F))
  {measure (fun l1l2 => (length (fst l1l2) + length (snd l1l2)))%nat} : F :=
    match p1p2 with
    | (nil, nil) => F.null
    | (nil, a2 :: p2') => F.null
    | (a1 :: p1', nil) => F.null
    | (a1 :: p1' , a2 :: p2') =>
      if I.ltb (fst a1) (fst a2) then add_error' (p1', a2::p2')
      else if I.ltb (fst a2) (fst a1) then add_error' (a1::p1', p2') 
      else F.add up (add_error_term a1 a2) (add_error' (p1',p2'))
    end.
Proof.
  intros; simpl; lia.
  intros; simpl; lia.
  intros; simpl; lia.
Defined.

Definition add_error p1 p2 : F := add_error' (p1,p2).

Lemma add_error_eq_nil_l : forall (p : list (I*F)), add_error nil p = F.null.
Proof.
  intros; unfold add_error; rewrite add_error'_equation; destruct p; trivial.
Qed.

Lemma add_error_eq_nil_r : forall (p : list (I*F)), add_error p nil = F.null.
Proof.
  intros; unfold add_error; rewrite add_error'_equation; destruct p; trivial.
Qed.

Lemma add_error_eq_cons_cons : forall a1 p1 a2 p2,
  add_error (a1::p1) (a2::p2) =
    match I.lt_eq_lt_dec (fst a1) (fst a2) with
    | inleft (left _) => add_error p1 (a2::p2)
    | inleft (right _) => F.add up (add_error_term a1 a2) (add_error p1 p2)
    | inright _ => add_error (a1::p1) p2
    end.
Proof.
  intros (a1,c1) p1 (a2,c2) p2.
  unfold add_error; rewrite add_error'_equation; simpl.
  destruct (I.lt_eq_lt_dec a1 a2). 1: destruct s.
  - replace (a1 <? a2) with true. reflexivity.
    apply eq_sym; now apply I.ltb_lt_spec.
  - replace (a1 <? a2) with false. replace (a2 <? a1) with false. reflexivity.
    apply eq_sym. apply I.ltb_nlt_spec. rewrite -> e. intro H. contradiction (I.lt_irrefl _ H).
    apply eq_sym. apply I.ltb_nlt_spec. rewrite -> e. intro H. contradiction (I.lt_irrefl _ H).
  - replace (a1 <? a2) with false. replace (a2 <? a1) with true. reflexivity.
    apply eq_sym; now apply I.ltb_lt_spec.
    apply eq_sym. apply I.ltb_nlt_spec. now apply I.lt_asymm.
Qed.

Lemma add_correct : forall (p1 p2 : Polynomial BsI FltF) (x : X), x ∈ D ->
  Rabs (ax_eval p1 x + P.ax_eval p2 x - P.ax_eval (add_approx p1 p2) x) <=
    F.injR (add_error p1 p2).
Proof.
  intros p1.
  induction p1 as [|a1 p1]; intros p2.
  2: induction p2 as [|a2 p2].

  (* nil, p2 *)
  - intros  x _; simpl.
    rewrite add_approx_eq_nil_l. rewrite add_error_eq_nil_l. simpl.
    stepl 0; [ rewrite F.null_spec; lra | symmetry; stepl (Rabs 0); [apply Rabs_R0|f_equal; ring]].

  (* a1::p1, nil *)
  - intros x _.
    rewrite add_approx_eq_nil_r.
    rewrite -> add_error_eq_nil_r.
    rewrite -> ax_eval_nil.
    rewrite F.null_spec.
    apply Req_le.
    rewrite <- Rabs_R0; f_equal.
    rewrite -> Rabs_R0.
    lra.

  (* a1::p1, a2::p2 *)
  - intros x Hx.
    rewrite add_approx_eq_cons_cons, add_error_eq_cons_cons.
    destruct (I.lt_eq_lt_dec (fst a1) (fst a2)) as [[Hlt | Heq] | Hgt].
    -- (* m1 < m2 *)
       rewrite (ax_eval_cons).
       replace (ax_eval ((fst a1, snd a1) :: add_approx p1 (a2::p2)) x) with
               (F.injR (snd a1) *(phi (fst a1) x) + (ax_eval (add_approx p1 (a2::p2)) x)); [|trivial].
       stepl (Rabs (ax_eval p1 x + ax_eval (a2::p2) x - ax_eval (add_approx p1 (a2::p2)) x)).
       apply (IHp1 (a2::p2)). exact Hx.
       f_equal. unfold ax_eval, ax_eval. simpl. 
       ring.
    -- (* m1 = m2 *)
       simpl.
       apply Rle_trans with ( F.injR (add_error_term a1 a2) + F.injR (add_error p1 p2) ).
       2: now apply F.add_up_le_spec.
       rewrite <- Heq; set (m:=fst a1).
       unfold add_error_term.
       set (c1:=snd a1); set (c2:=snd a2).
       stepl (Rabs ( ( (F.injR c1 + F.injR c2) * (phi m x) - F.injR (F.add_near c1 c2) * (phi m x) )
                         + (ax_eval p1 x + ax_eval p2 x - ax_eval (add_approx p1 p2) x) ) ).
       2: f_equal; simpl; unfold ax_eval, add_approx; simpl; ring.
       apply Rle_trans with (Rabs ( F.injR (F.add_near c1 c2) - (F.injR c1 + F.injR c2) )
                                 * Rabs (phi m x)
                               + Rabs (ax_eval p1 x + ax_eval p2 x - ax_eval (add_approx p1 p2) x) ).
       --- rewrite <- Rabs_mult.
           replace ((F.injR (F.add_near c1 c2) - (F.injR c1 + F.injR c2)) * (phi m x)) with
             (F.injR (F.add_near c1 c2)*(phi m x) - (F.injR c1 + F.injR c2)*(phi m x)); [|ring].
           rewrite Rabs_minus_sym; apply Rabs_triang; rewrite Rabs_minus_sym; apply Rabs_triang.
       --- apply Rplus_le_compat; [| apply (IHp1 _ _ Hx)].
           apply Rle_trans with (Rabs (F.injR (F.add_near c1 c2) - (F.injR c1 + F.injR c2))).
           ---- stepr ( (Rabs (F.injR (F.add_near c1 c2) - (F.injR c1 + F.injR c2))) * 1); [|ring].
               apply Rmult_le_compat_l; [apply Rabs_pos|].
               apply I.unit_dom. exact Hx.
           ---- unfold F.add_near, F.add_up, F.add_down.
                replace F.add with (F.apply Add); [|trivial].
                replace Rplus with (Rapply Add); [|trivial].
                unfold add_error_term.
                apply F.op_near_up_down_sub_hlf_up_spec.

    -- (* 3 *)
       rewrite (ax_eval_cons).
       replace (ax_eval ((fst a2, snd a2) :: add_approx (a1::p1) p2) x) with
               (F.injR (snd a2) * (phi (fst a2) x) + (ax_eval (add_approx (a1::p1) p2) x)); [|trivial].
       stepl (Rabs (ax_eval (a1::p1) x + ax_eval p2 x - ax_eval (add_approx (a1::p1) p2) x)).
       --- apply IHp2. exact Hx.
       --- f_equal. unfold ax_eval, ax_eval. simpl. ring.
Qed.


End PolynomialAdd_section.
End P.

Module PM.
Section PolynomialModelAdd_section.

Context `{I : Type} `{BsI : Basis I}.
Context `{F : Type} `{FltF : Float F}.
Abbreviation X := I.X.
Abbreviation phi := I.phi.
Abbreviation D := I.D.

Definition add_error (t1 t2 : PolynomialModel BsI FltF) : F := 
  F.add_up (F.add_up t1.(error) t2.(error)) (P.add_error t1.(polynomial) t2.(polynomial)).


Definition add (t1 t2 : PolynomialModel BsI FltF) : PolynomialModel BsI FltF :=
  {| polynomial:= P.add_approx t1.(polynomial) t2.(polynomial);
     error:=add_error t1 t2 |}.



Theorem add_correct : forall (t1 t2: PolynomialModel BsI FltF) (f1 f2 : X -> R),
   PM.models D t1 f1 -> PM.models D t2 f2 -> PM.models D (add t1 t2) (fun x=> f1(x)+ f2(x)).
Proof.
  intros t1 t2 f1 f2 H1 H2 x Hx.
  specialize (H1 x Hx); specialize (H2 x Hx).
  destruct t1 as [p1 e1]; destruct t2 as [p2 e2].
  unfold add_error.
  simpl in *.

  apply Rle_trans with (F.injR e1 + F.injR e2 + F.injR (P.add_error p1 p2)).
  - set (pp1:= P.ax_eval p1).
    set (pp2:= P.ax_eval p2).
    set (pp12:= P.ax_eval (P.add_approx p1 p2)).
    unfold P.ax_eval in *.
    rewrite Rabs_minus_sym.
    stepl ( Rabs ( (f1 x - pp1 x) + (f2 x - pp2 x) + ( (pp1 x + pp2 x) - pp12 x) ) ); [|f_equal; unfold pp12; ring].
    apply Rle_trans with ( Rabs ( (f1 x - pp1 x) + (f2 x - pp2 x) ) + Rabs ( (pp1 x + pp2 x) - pp12 x) ); [apply Rabs_triang |].
    apply Rplus_le_compat.
    apply Rle_trans with ( Rabs (f1 x - pp1 x) + Rabs (f2 x - pp2 x) );
      [ apply Rabs_triang
      | apply Rplus_le_compat; rewrite Rabs_minus_sym; assumption
      ].
    apply P.add_correct; assumption.
  - apply Rle_trans with (F.injR (F.add up e1 e2) + F.injR (P.add_error p1 p2) ).
    -- apply Rplus_le_compat_r. apply F.add_up_le_spec.
    -- apply F.add_up_le_spec.
Qed.

Close Scope R_scope.

End PolynomialModelAdd_section.

End PM.
