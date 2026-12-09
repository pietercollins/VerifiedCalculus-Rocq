(******************************************************************************
 *  Functions/PolynomialModelsSweep.v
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


Require Export RealAddenda.
Require Export Floats.
Require Export PolynomialModels.
From Stdlib Require Import Ensembles.
From Stdlib Require Import Sets.Relations_1.
From Stdlib Require Import Recdef.
From Stdlib Require Import Lia.


Section Polynomial_Model_Sweep.

Context `{I : Type}.
Context `{ltbI : I -> I -> bool }.
Context `{OrderI : Order I (fun i1 i2 => ltbI i1 i2 = true)}.
Context `{lt_eq_lt_decI : let ltI := fun i1 i2 => ltbI i1 i2 = true in forall i1 i2 : I, {ltI i1 i2} + {eq i1 i2} + {ltI i2 i1}}.
Context `{X : Type} `{phi : I -> X -> R}.
Context `{F : Type} `{FltF : Float F}.
Context `{D : Ensemble X}.

Definition ltI i1 i2 := ltbI i1 i2 = true.
Definition leI i1 i2 := ltI i1 i2 \/ i1=i2. 
Lemma Ilt_le_incl : forall i1 i2, ltI i1 i2 -> leI i1 i2.
Proof. intros i1 i2 H. unfold leI. left. exact H. Qed.
Lemma Ieq_le_incl : forall i1 i2, i1 = i2 -> leI i1 i2.
Proof. intros i1 i2 H. unfold leI. right. exact H. Qed.
Axiom Ilt_trans : forall i1 i2 i3 : I, ltI i1 i2 -> ltI i2 i3 -> ltI i1 i3.
Lemma Ilt_le_trans : forall i1 i2 i3, ltI i1 i2 -> leI i2 i3 -> ltI i1 i3.
Proof. intros i1 i2 i3 H12 H23. destruct H23 as [H23|H23]. now apply (Ilt_trans _ i2). now rewrite <- H23. Qed.
Lemma Ile_trans : forall i1 i2 i3, leI i1 i2 -> leI i2 i3 -> leI i1 i3.
Proof. intros i1 i2 i3 H12 H23. destruct H12 as [H12|H12]; destruct H23 as [H23|H23]. 
  left; now apply (Ilt_trans _ i2). left; now rewrite <- H23. left; now rewrite -> H12. right; now apply (eq_trans H12 H23). Qed.

Declare Scope I_scope.
Delimit Scope I_scope with I.
Open Scope I_scope.
Infix "<" := ltI.
Infix "<=" := leI.
Close Scope I_scope.

Definition Iis_sorted_fst := @PolynomialModels.is_sorted_fst I F ltI.
Definition IPax_eval := @PolynomialModels.Pax_eval I ltbI X phi F FltF.

(*
Fixpoint Psweep (r : (I * F) -> bool) (p : Polynomial I F) : (Polynomial I F * F) :=
  match p with
  | nil => (nil,F.null)
  | p0 :: p1 => let (sp1, e1) := (Psweep r p1) in
                  if (r p0) then (rp1, F.add up (F.abs (snd p0)) e1) else (p0 :: sp1, e1)
  end
.
*)

Fixpoint Psweep (r : (I * F) -> bool) (p : Polynomial ltbI phi F) : (Polynomial ltbI phi F * F) :=
  match p with
  | nil => (nil,F.null)
  | t0 :: p1 => if (r t0)
                  then (fst (Psweep r p1), F.add up (F.abs (snd t0)) (snd (Psweep r p1)))
                  else (t0 :: fst (Psweep r p1), snd (Psweep r p1))
  end
.

Fixpoint Psweep_ax_error (r : (I * F) -> bool) (p : Polynomial ltbI phi F) : R :=
  match p with
  | nil => 0%R
  | t0::p1 => (if (r t0) then Rabs (F.injR (snd t0)) else 0%R) + Psweep_ax_error r p1
  end.

Lemma Psweep_ax_error_true : forall r a0 p1, (true = r a0) ->
  Psweep_ax_error r (a0::p1) = Rabs (F.injR (snd a0)) + Psweep_ax_error r p1.
Proof.
  intros. simpl. rewrite <- H. simpl. reflexivity.
Qed.

Lemma Psweep_ax_error_false : forall r a0 p1, (false = r a0) ->
  Psweep_ax_error r (a0::p1) = Psweep_ax_error r p1.
Proof.
  intros. simpl. rewrite <- H. simpl. apply Rplus_0_l.
Qed.


Lemma list_head_some : forall {T} (l : list T) (t0 : T), (head l = Some t0) -> (exists l1, l=t0::l1).
Proof.
  intros T l t0 H.
  destruct l.
  - inversion H.
  - unfold hd_error in H. inversion H. simpl. exists l. reflexivity.
Qed.

Lemma Psweep_true : forall r t0 p1, (true = r t0) -> fst (Psweep r (t0::p1)) = fst (Psweep r p1).
Proof.
  intros. simpl. rewrite <- H. simpl. reflexivity.
Qed.

Lemma Psweep_false : forall r t0 p1, (false = r t0) -> fst (Psweep r (t0::p1)) = t0 :: fst (Psweep r p1).
Proof.
  intros. simpl. rewrite <- H. simpl. reflexivity.
Qed.

Lemma Psweep_error_true : forall r t0 p1, (true = r t0) ->
  snd (Psweep r (t0::p1)) = F.add up (F.abs (snd t0)) (snd (Psweep r p1)).
Proof.
  intros. simpl. rewrite <- H. simpl. reflexivity.
Qed.

Lemma Psweep_error_false : forall r t0 p1, (false = r t0) ->
  snd (Psweep r (t0::p1)) = snd (Psweep r p1).
Proof.
  intros. simpl. rewrite <- H. simpl. reflexivity.
Qed.


Lemma Psweep_head_true : forall r t0 p1, (true = r t0) -> head (fst (Psweep r (t0::p1))) = head (fst (Psweep r p1)).
Proof.
  intros. simpl. rewrite <- H. simpl. reflexivity.
Qed.

Lemma Psweep_head_false : forall r t0 p1, (false = r t0) -> head (fst (Psweep r (t0::p1))) = Some t0.
Proof.
  intros. simpl. rewrite <- H. simpl. reflexivity.
Qed.

(* FIXME: Correct scopes to use ((fst t0) <= (fst st0))%I *)
Lemma Psweep_head_leq : forall (r:I*F->bool) (p:list (I*F)), (Iis_sorted_fst p) ->
  match (head p, head (fst (Psweep r p))) with
    | (Some t0,Some st0) => ((fst t0) <= (fst st0))%I
    | (_,_) => True
  end.
Proof.
  intros r p Hsrtp.
  induction p as [|a0 p1].
  - simpl. trivial.
  - simpl.
    remember (r a0) as ra0.
    destruct ra0.
    -- (* Case (r a0) = true : drop a0 *)
       remember (fst (Psweep r p1)) as swp1.
       assert (Iis_sorted_fst p1) as Hsrtp1. { apply (is_sorted_fst_cons_inv a0). exact Hsrtp. }
       apply IHp1 in Hsrtp1 as IHp1'.
       destruct p1 as [|a1 p2].
       --- simpl in Heqswp1. rewrite -> Heqswp1. simpl. trivial.
       --- simpl in IHp1'.
           destruct swp1 as [|swa1 swp2]. simpl. trivial.
           assert ((fst a1 <= fst swa1)%I) as Ha1. { apply IHp1'. }
           assert ((fst a0 < fst a1)%I) as Ha0. { apply (is_sorted_fst_cons_lt a0 a1 p2). exact Hsrtp. }
           simpl.
           apply (Ile_trans _ (fst a1)).  apply Ilt_le_incl. exact Ha0. exact Ha1.
    -- (* Case (r a0) = true : keep a0 *)
       simpl. apply Ieq_le_incl. reflexivity.
Qed.


Proposition Psweep_sorted : forall r p, Iis_sorted_fst p -> Iis_sorted_fst (fst (Psweep r p)).
Proof.
  intros r p Hsrtp.

  induction p as [|a0 p1 IHp1].
  - simpl. trivial.
  - assert (Iis_sorted_fst p1) as Hsrtp1. {
      apply (is_sorted_fst_cons_inv a0).
      exact Hsrtp.
    }
    assert (Iis_sorted_fst (fst (Psweep r p1))) as Hsrtswp1. {
      apply IHp1.
      exact Hsrtp1.
    }
    apply (Psweep_head_leq r p1) in Hsrtp1 as Hswa1.
    remember (r a0) as ra0.
    destruct ra0.
    -- (* Case drop term a0. *)
       rewrite -> Psweep_true by (exact Heqra0).
       exact Hsrtswp1.
    -- (* Case keep term a0. *)
       rewrite -> Psweep_false by (exact Heqra0).
       remember (fst (Psweep r p1)) as swp1.
       destruct swp1 as [|swa1 swp2].
       exact (is_sorted_fst_one a0).
       apply (is_sorted_fst_cons a0 (swa1::swp2) swa1).
       --- trivial.
       --- destruct p1 as [|a1 p2].
           ---- unfold Psweep in Heqswp1. simpl. inversion Heqswp1.
           ---- apply (Ilt_le_trans _ (fst a1)).
                ----- apply (is_sorted_fst_cons_lt _ _ p2). exact Hsrtp.
                ----- apply Hswa1.
       --- exact Hsrtswp1.
Qed.




Lemma Psweep_head_leq' : forall r p, 
  (Iis_sorted_fst p) -> (fst (Psweep r p)) <> nil -> 
    (exists t st, (head p = Some t /\ head (fst (Psweep r p)) = Some st /\ (fst t <= fst st)%I)).
Proof.
   intros r p.
   induction p.
   - simpl. contradiction.
   - intros Hsrtp Hnil.
     rename p into p1, a into t0.
     exists t0.
     remember (r t0) as rt0.
     destruct rt0.
     -- simpl.
        rewrite <- Heqrt0.
        simpl.
        assert (Iis_sorted_fst p1) as Hsrtp1. {
          apply (is_sorted_fst_cons_inv t0 p1). exact Hsrtp. }
        assert (fst (Psweep r p1) <> nil) as Hnilp1. {
          rewrite <- (Psweep_true r t0) by (exact Heqrt0). exact Hnil.
        }
        apply IHp in Hsrtp1 as IHp'.
        destruct IHp' as [t1 IHp']. destruct IHp' as [st1 IHp'].
        destruct IHp' as [Ht1 IHp'].
        destruct IHp' as [Hswp1  Ht1lest1].
        exists st1.
        split.
          reflexivity.
        split.
          exact Hswp1.
          apply (Ile_trans _ (fst t1) _).
          apply Ilt_le_incl.
          apply (is_sorted_fst_cons_lt _ _ (tl p1)).
          assert (p1 = t1::tl p1) as Hp1. {
            apply hd_error_tl_repr. split. exact Ht1. reflexivity.
          }
          rewrite <- Hp1. apply Hsrtp. exact Ht1lest1.
          exact Hnilp1.
     -- simpl.
        rewrite <- Heqrt0.
        simpl.
        exists t0.
        split. trivial. split. trivial. apply Ieq_le_incl. reflexivity.
Qed.




Proposition Psweep_sorted' : forall r p, Iis_sorted_fst p -> Iis_sorted_fst (fst (Psweep r p)).
Proof.
  intros r p Hsrtp.

  induction p as [|a0 p1 IHp1].
  - simpl. trivial.
  - assert (Iis_sorted_fst p1) as Hsrtp1. {
      apply (is_sorted_fst_cons_inv a0).
      exact Hsrtp.
    }
    assert (Iis_sorted_fst (fst (Psweep r p1))) as Hsrtswp1. {
      apply IHp1.
      exact Hsrtp1.
    }
    remember (r a0) as ra0.
    destruct ra0.
    -- (* Case drop term a0. *)
       rewrite -> Psweep_true by (exact Heqra0).
       exact Hsrtswp1.
    -- (* Case keep term a0. *)
       rewrite -> Psweep_false by (exact Heqra0).
       remember (fst (Psweep r p1)) as swp1.
       destruct swp1 as [|swa1 swp2].
       exact (is_sorted_fst_one a0).
       apply (is_sorted_fst_cons a0 (swa1::swp2) swa1).
       --- trivial.
       --- destruct p1 as [|a1 p2].
           ---- unfold Psweep in Heqswp1. simpl. inversion Heqswp1.
           ---- apply (Ilt_le_trans _ (fst a1)).
                apply (is_sorted_fst_cons_lt _ _ p2). exact Hsrtp.
                remember (a1::p2) as p1.
                assert (exists a1' sa1', (head p1 = Some a1' /\ head (fst (Psweep r p1)) = Some sa1' /\ (fst a1' <= fst sa1')%I)) as H. {
                  apply Psweep_head_leq'.
                    exact Hsrtp1.
                    rewrite <- Heqswp1. discriminate.
                }
                destruct H as [a1' H]. destruct H as [swa1' H].
                destruct H as [Ha1 H]. destruct H as [Hswa1 H].
                rewrite -> Heqp1 in Ha1. simpl in Ha1. injection Ha1 as Ha1.
                rewrite <- Heqswp1 in Hswa1. simpl in Hswa1. injection Hswa1 as Hswa1.
                rewrite <- Ha1 in H.
                rewrite <- Hswa1 in H.
                exact H.
       --- exact Hsrtswp1.
Qed.

Definition PMsweep (r : (I * F) -> bool) (t : PolynomialModel) : PolynomialModel :=
  match t with
  | {| polynomial:=p; error :=e |} =>
        {| polynomial:=fst (Psweep r p); error := F.add up e (snd (Psweep r p)) |}
  end.

Definition Pmodels (p : Polynomial ltbI phi F) f e := forall x, x ∈ D -> (Rabs (IPax_eval p x - f x) <= e)%R.

Theorem Psweep_pre_correct : forall r p f e,
  Pmodels p f e -> Pmodels (fst (Psweep r p)) f (Psweep_ax_error r p + e).
Proof.
  intros r p f e.
  intro H.
  intros x Hx.
  specialize (H x Hx).
  revert e f H.

  induction p as [|a0 p1].
  - intros e f.
    simpl.
    rewrite -> Rplus_0_l.
    tauto.
  - intros e f.
    remember (fun x => (f x - F.injR (snd a0) * (phi (fst a0) x))) as f1.
    remember (f x - F.injR (snd a0) * (phi (fst a0) x)) as f1x.
    remember (r a0) as ra0.
    destruct ra0.
    -- (* Case r a0 = true : drop term *)
       simpl; rewrite <- Heqra0; simpl.
       remember (Rabs (F.injR (snd a0)) + e) as e1.
       specialize (IHp1 e f1).
       assert (IPax_eval (a0::p1) x - f x = IPax_eval p1 x - f1 x) as Hf1. {
         rewrite -> Heqf1. simpl. ring. }
       unfold IPax_eval in *.
       rewrite -> Pax_eval_cons in Hf1. rewrite -> Hf1.
       intros Hp1x.
       apply IHp1 in Hp1x as IHp1x.
       assert ((Rabs (IPax_eval (fst (Psweep r p1)) x - f x) <=
         Rabs (IPax_eval (fst (Psweep r p1)) x - f1 x) + Rabs (f1 x - f x))%R) as Hd;
           [apply Rabs_dist_triang|].
       assert (f1 x - f x = - (F.injR (snd a0)) * (phi (fst a0)x)) as Hy0. {
         rewrite -> Heqf1. ring. }
       apply (Rle_trans _ _ _ Hd).
       apply Rle_trans with ((Psweep_ax_error r p1 + e) + Rabs (f1 x - f x)).
       --- apply Rplus_le_compat_r. exact IHp1x.
       --- rewrite -> Hy0.
           rewrite <- Ropp_mult_distr.
           rewrite -> Rabs_Ropp.
           assert ((Rabs (F.injR (snd a0) * phi (fst a0) x) <= Rabs (F.injR (snd a0)))%R) as Ha0. {
             rewrite -> Rabs_mult.
             stepr (Rabs (F.injR (snd a0))*1).
             - apply Rmult_le_compat_l.
               apply Rabs_pos.
               apply (@unit_dom I X phi D).
               exact Hx.
             - now rewrite -> Rmult_1_r.
           }
           apply Rle_trans with ((Psweep_ax_error r p1 + e) + Rabs(F.injR (snd a0))). {
             apply Rplus_le_compat_l. exact Ha0. }
           remember (Psweep_ax_error r p1) as swe1.
           remember (Rabs (F.injR (snd a0))) as e0.
           assert (swe1 + e + e0 = e0 + swe1 + e) as Heq by  (ring).
           right. exact Heq.
    -- (* Case r a0 = true : keep term *)
       simpl; rewrite <- Heqra0; simpl.
       specialize (IHp1 e f1).
       intro Hp0.
       replace (F.injR (snd a0) * (phi (fst a0) x) + IPax_eval (fst (Psweep r p1)) x - f x)
         with (IPax_eval (fst (Psweep r p1)) x - f1 x); [|rewrite -> Heqf1; ring].
       rewrite -> Rplus_0_l.
       apply IHp1.
       rewrite -> Heqf1.
       replace (IPax_eval p1 x - (f x - F.injR (snd a0) * (phi (fst a0) x)))
          with (F.injR (snd a0) * (phi (fst a0) x) + IPax_eval p1 x - f x).
       exact Hp0.
       ring.
Qed.


Theorem PMsweep_correct : forall r (t : PolynomialModel) f, PMmodels D t f -> PMmodels D (PMsweep r t) f.
Proof.
  intros r t f.
  intro H.
  intros x Hx.
  destruct t as [p e].
  unfold PMmodels in H.
  simpl in H. simpl.
  apply Rle_trans with ((Psweep_ax_error r p) + (F.injR e)).
  - assert (Pmodels (fst (Psweep r p)) f (Psweep_ax_error r p + (F.injR e)) ) as Hm. {
      apply Psweep_pre_correct. unfold Pmodels. exact H. }
    unfold Pmodels in Hm.
    apply Hm. apply Hx.
  - clear H.
    revert e.
    induction p as [|a0 p1].
    -- intro e. simpl. rewrite -> Rplus_comm.
       replace 0 with (F.injR (F.of_nat 0%nat)) by (apply F.ninjr_spec).
       apply F.add_up_le_spec.
    -- intro e.
       remember (r a0) as ra0.
       destruct ra0.
       --- rewrite -> Psweep_ax_error_true by (exact Heqra0).
           rewrite -> Psweep_error_true by (exact Heqra0).
           (* Take e:=F.abs (snd a0) in IHp1.
              This is not the original intention of the induction,
                but handles the second F.add up. *)
              rewrite <- F.abs_exact_spec in *.
              apply Rle_trans with (F.injR (F.add up (F.abs (snd a0)) (snd (Psweep r p1)))+F.injR e).
              ---- apply Rplus_le_compat_r. rewrite -> Rplus_comm. apply IHp1.
              ---- rewrite -> Rplus_comm. apply F.add_up_le_spec.
       --- rewrite -> Psweep_ax_error_false by (exact Heqra0).
           rewrite -> Psweep_error_false by (exact Heqra0).
           apply IHp1.
Qed.


Close Scope R_scope.

End Polynomial_Model_Sweep.
