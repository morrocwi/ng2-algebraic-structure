(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee *)
(* SPDX-License-Identifier: MIT *)
(** * thm:recon, sub-statement R5, for every dimension n >= 1.

    Paper carrier lines:
      tex 41: "Fix $n\ge1$, $A=A^T\in\Q^{n\times n}$ and $x\in\Q^n$."
      tex 43: "T=(v_j^Tv_j,\ v_j^TAv_j)_{j=0}^{n-1} =(m_0,m_1,\ldots,m_{2n-1})."
      tex 49: "Given only $n$ and a record acquired by \eqref{eq:tape}, one can recover the
               unique monic polynomial $p$ of least degree with $p(A)x=0$. If $x\ne0$, ..."

    R5 (zero seed): the (n,T)-only decoder [dec_d]/[dec_p] of [NG2Base] returns
    d = 0 exactly when x = 0, and then p = 1 (the coefficient list [1]).
    The decoder sees only [n] and the record; A and x enter only through [acquire].
    No symmetry of A is needed for this sub-statement. *)

From Coq Require Import QArith Qcanon List Arith Lia.
From NG2 Require Import NG2Base.
Import ListNotations.
Open Scope Qc_scope.

Lemma Qsq_nonneg (q : Q) : (0 <= q * q)%Q.
Proof.
  destruct (Qlt_le_dec q 0) as [H|H].
  - setoid_replace (q * q)%Q with ((- q) * (- q))%Q by ring.
    assert (H' : (0 <= - q)%Q).
    { apply Qlt_le_weak in H. apply Qopp_le_compat in H. exact H. }
    apply Qmult_le_0_compat; exact H'.
  - apply Qmult_le_0_compat; assumption.
Qed.

Lemma Qcsq_nonneg (a : Qc) : 0 <= a * a.
Proof.
  change (Qred 0 <= Qred (this a * this a))%Q.
  apply Qred_le. apply Qsq_nonneg.
Qed.

Lemma sumf_nonneg : forall n f, (forall i, (i < n)%nat -> 0 <= f i) -> 0 <= sumf n f.
Proof.
  induction n as [|n IH]; simpl; intros f H.
  - apply Qcle_refl.
  - replace 0 with (0 + 0) by ring.
    apply Qcplus_le_compat; [apply IH; intros; apply H; lia | apply H; lia].
Qed.

Lemma Qc_sum_nonneg_zero : forall a b, 0 <= a -> 0 <= b -> a + b = 0 -> a = 0 /\ b = 0.
Proof.
  intros a b Ha Hb E.
  assert (Ea : a <= 0).
  { rewrite <- E. replace a with (a + 0) at 1 by ring.
    apply Qcplus_le_compat; [apply Qcle_refl | exact Hb]. }
  assert (Eb : b <= 0).
  { rewrite <- E. replace b with (0 + b) at 1 by ring.
    apply Qcplus_le_compat; [exact Ha | apply Qcle_refl]. }
  split; apply Qcle_antisym; assumption.
Qed.

Lemma sumf_nonneg_zero : forall n f, (forall i, (i < n)%nat -> 0 <= f i) ->
  sumf n f = 0 -> forall i, (i < n)%nat -> f i = 0.
Proof.
  induction n as [|n IH]; simpl; intros f H E i Hi; [lia|].
  destruct (Qc_sum_nonneg_zero _ _ (sumf_nonneg n f (fun k Hk => H k ltac:(lia)))
              (H n ltac:(lia)) E) as [E1 E2].
  destruct (Nat.eq_dec i n) as [->|Hne]; [exact E2|].
  apply (IH f); [intros; apply H; lia | exact E1 | lia].
Qed.

(** [x^T x = 0] iff [x = 0] on the declared index range. *)
Theorem dot_self_zero : forall n x, dot n x x = 0 <-> veq n x zerov.
Proof.
  intros n x. unfold dot, veq, zerov. split.
  - intros E i Hi.
    pose proof (sumf_nonneg_zero n (fun k => x k * x k)
                  (fun k _ => Qcsq_nonneg (x k)) E i Hi) as Z.
    destruct (Qcmult_integral _ _ Z); assumption.
  - intros Z. apply sumf_zero. intros i Hi. rewrite (Z i Hi). ring.
Qed.

(** The first record entry is [v_0^T v_0 = x^T x]. *)
Lemma acquire_head : forall n A x, (1 <= n)%nat -> nth 0 (acquire n A x) 0 = dot n x x.
Proof.
  intros [|n] A x Hn; [lia|]. reflexivity.
Qed.

Lemma det1 : forall M, det 1 M = M O O.
Proof. intros M. simpl. unfold sgn. simpl. ring. Qed.

Lemma dfind_ge : forall T f r, (r <= dfind T f r)%nat.
Proof.
  intros T. induction f as [|f IH]; intros r; simpl; [lia|].
  destruct (Qceqb _ _); [lia|]. specialize (IH (S r)). lia.
Qed.

(** R5, general: for every n >= 1, every A (no symmetry used) and every x,
    the decoded d is 0 iff x = 0; in that case the decoded p is the constant 1. *)
Theorem recon_R5 : forall n A x, (1 <= n)%nat ->
  (dec_d n (acquire n A x) = O <-> veq n x zerov) /\
  (veq n x zerov -> dec_p n (acquire n A x) = [1]).
Proof.
  intros n A x Hn.
  assert (Hd : dec_d n (acquire n A x) = O <-> veq n x zerov).
  { rewrite <- dot_self_zero, <- (acquire_head n A x Hn).
    destruct n as [|n']; [lia|].
    unfold dec_d. cbn [dfind]. rewrite det1. unfold hankel, tm. cbn [Nat.add].
    destruct (Qceqb (nth 0 (acquire (S n') A x) 0) 0) eqn:E.
    - apply Qceqb_true in E. split; auto.
    - apply Qceqb_false in E. split; intros H; [|contradiction].
      pose proof (dfind_ge (acquire (S n') A x) n' 1). lia. }
  split; [exact Hd|].
  intros Hx. apply Hd in Hx. unfold dec_p. rewrite Hx. reflexivity.
Qed.

(** R5, contrapositive form: a nonzero coordinate of x forces a nonzero decoded d. *)
Theorem recon_R5_nonzero : forall n A x i, (i < n)%nat -> x i <> 0 ->
  dec_d n (acquire n A x) <> O.
Proof.
  intros n A x i Hi Hx E.
  apply (proj1 (recon_R5 n A x ltac:(lia))) in E. exact (Hx (E i Hi)).
Qed.
