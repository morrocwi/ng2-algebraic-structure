(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee *)
(* SPDX-License-Identifier: MIT *)
(** * Proposition prop:root (exact, finite).

    Paper carrier, tex 95-99:
      "The record of the endpoint seed $x=e_0$ for the four-vertex path Laplacian
       L = [[1,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,1]]
       determines an abstract two-dimensional sector whose shifted operator
       generates the quadratic field $\Q(\sqrt2)$."
    Proof data, tex 104-120:
      "T=(1,1,2,5,14,42,132,428)", "G = [[1,1,2,5],[1,2,5,14],[2,5,14,42],[5,14,42,132]]",
      "\det G=1", "G(0,-4,10,-6)^T=-(14,42,132,428)^T",
      "p(t)=t^4-6t^3+10t^2-4t=t(t-2)(t^2-4t+2)",
      "S=C-2I_4, w=C(C-2I_4)e_0", "w\ne0", "(S^2-2I_4)w=0",
      "The vectors w,Sw are independent: dependence would imply Sw=rw with r\in\Q, hence r^2=2",
      "S_W=[[0,2],[1,0]], S_W^2=2I_2", "The matrices aI_2+bS_W are uniquely indexed by rational pairs (a,b)",
      "Their product corresponds to (ac+2bd,ad+bc)",
      "a nonzero pair has inverse (aI_2-bS_W)/(a^2-2b^2)",
      "The source embedding, if L is given, has basis L(L-2I)x=(0,-1,1,0)^T and
       (L-2I)L(L-2I)x=(1,-1,1,-1)^T."
    The decoded objects [C], [p], [G] below are computed by the general decoder
    [dec_*] of NG2Base from the dimension 4 and the eight literals only. *)

From Coq Require Import QArith Qcanon List Arith Lia ZArith.
Import ListNotations.
From NG2 Require Import NG2Base NG2Sqrt2.
Open Scope Qc_scope.

Definition L4 : mat := mkmat [[1;-1;0;0];[-1;2;-1;0];[0;-1;2;-1];[0;0;-1;1]]%Z.
Definition e0 : vec := unitv 0.
Definition T_P4 : list Qc := lits [1;1;2;5;14;42;132;428]%Z.

Theorem root_L4_symmetric : symmetric 4 L4.
Proof. apply symb_true. vm_compute. reflexivity. Qed.

Theorem root_record : acquire 4 L4 e0 = T_P4.
Proof. apply Qclist_eqb_true. vm_compute. reflexivity. Qed.

Theorem root_gram_literal :
  mlist 4 (dec_G T_P4) = map lits [[1;1;2;5];[1;2;5;14];[2;5;14;42];[5;14;42;132]]%Z.
Proof.
  unfold mlist, vlist. simpl.
  repeat (f_equal; [apply Qclist_eqb_true; vm_compute; reflexivity|]). reflexivity.
Qed.

Theorem root_det_G : det 4 (dec_G T_P4) = 1.
Proof. apply Qceqb_true. vm_compute. reflexivity. Qed.

Theorem root_gram_solve :
  vlist 4 (mv 4 (dec_G T_P4) (mkvec [0;-4;10;-6]%Z)) = lits [-14;-42;-132;-428]%Z.
Proof. apply Qclist_eqb_true. vm_compute. reflexivity. Qed.

Theorem root_decode_d : dec_d 4 T_P4 = 4%nat.
Proof. vm_compute. reflexivity. Qed.

(** The general decoder, run on (4, T) alone, returns p = (0,-4,10,-6,1). *)
Theorem root_decode_p : dec_p 4 T_P4 = lits [0;-4;10;-6;1]%Z.
Proof. apply Qclist_eqb_true. vm_compute. reflexivity. Qed.

(** t(t-2)(t^2-4t+2) = t^4-6t^3+10t^2-4t. *)
Theorem root_factorization :
  pmul (lits [0;1]%Z) (pmul (lits [-2;1]%Z) (lits [2;-4;1]%Z)) = lits [0;-4;10;-6;1]%Z.
Proof. apply Qclist_eqb_true. vm_compute. reflexivity. Qed.

Definition shiftm (M : mat) (s : Qc) : mat := fun i j => M i j - s * idm i j.
Definition C4 : mat := dec_C 4 T_P4.
Definition S4 : mat := shiftm C4 (qz 2).
Definition w4 : vec := mv 4 C4 (mv 4 S4 e0).
Definition Sw4 : vec := mv 4 S4 w4.

Lemma w4_list : vlist 4 w4 = lits [0;-2;1;0]%Z.
Proof. apply Qclist_eqb_true. vm_compute. reflexivity. Qed.
Lemma Sw4_list : vlist 4 Sw4 = lits [0;4;-4;1]%Z.
Proof. apply Qclist_eqb_true. vm_compute. reflexivity. Qed.

Lemma w4_1 : w4 1%nat = qz (-2).
Proof. apply Qceqb_true. vm_compute. reflexivity. Qed.
Lemma w4_2 : w4 2%nat = qz 1.
Proof. apply Qceqb_true. vm_compute. reflexivity. Qed.
Lemma Sw4_1 : Sw4 1%nat = qz 4.
Proof. apply Qceqb_true. vm_compute. reflexivity. Qed.
Lemma Sw4_2 : Sw4 2%nat = qz (-4).
Proof. apply Qceqb_true. vm_compute. reflexivity. Qed.

Theorem root_w_nonzero : exists i, (i < 4)%nat /\ w4 i <> 0.
Proof.
  exists 1%nat. split; [lia|]. rewrite w4_1. apply Qceqb_false. vm_compute. reflexivity.
Qed.

(** (S^2 - 2I) w = 0. *)
Theorem root_w_annihilated :
  veq 4 (fun i => mv 4 S4 (mv 4 S4 w4) i - qz 2 * w4 i) zerov.
Proof. apply vlist_veq. apply Qclist_eqb_true. vm_compute. reflexivity. Qed.

(** Generic two-vector independence from a nonzero 2x2 minor. *)
Lemma indep2 : forall u0 u1 v0 v1 a b : Qc,
  u0 * v1 - u1 * v0 <> 0 ->
  a * u0 + b * v0 = 0 -> a * u1 + b * v1 = 0 -> a = 0 /\ b = 0.
Proof.
  intros u0 u1 v0 v1 a b D H0 H1.
  assert (Ea : a * (u0 * v1 - u1 * v0) = 0).
  { transitivity ((a * u0 + b * v0) * v1 - (a * u1 + b * v1) * v0); [ring|].
    rewrite H0, H1. ring. }
  assert (Eb : b * (u0 * v1 - u1 * v0) = 0).
  { transitivity ((a * u1 + b * v1) * u0 - (a * u0 + b * v0) * u1); [ring|].
    rewrite H0, H1. ring. }
  split.
  - destruct (Qcmult_integral _ _ Ea) as [H|H]; [exact H| contradiction].
  - destruct (Qcmult_integral _ _ Eb) as [H|H]; [exact H| contradiction].
Qed.

(** w and Sw are independent. *)
Theorem root_w_Sw_independent : forall a b : Qc,
  veq 4 (fun i => a * w4 i + b * Sw4 i) zerov -> a = 0 /\ b = 0.
Proof.
  intros a b H.
  pose proof (H 1%nat ltac:(lia)) as H1. pose proof (H 2%nat ltac:(lia)) as H2.
  unfold zerov in H1, H2. rewrite w4_1, Sw4_1 in H1. rewrite w4_2, Sw4_2 in H2.
  apply (indep2 (qz (-2)) (qz 1) (qz 4) (qz (-4)) a b); auto.
  apply Qceqb_false. vm_compute. reflexivity.
Qed.

Lemma mv_ext : forall n A u v, veq n u v -> veq n (mv n A u) (mv n A v).
Proof.
  unfold veq, mv, dot. intros n A u v H i Hi. apply sumf_ext. intros k Hk.
  rewrite H by exact Hk. reflexivity.
Qed.

Lemma mv_scal : forall n A r u i, mv n A (fun k => r * u k) i = r * mv n A u i.
Proof.
  intros. unfold mv, dot. rewrite <- sumf_scal_l. apply sumf_ext. intros. ring.
Qed.

(** The paper's route (tex 114): Sw = r w for a rational r would force r^2 = 2. *)
Theorem root_no_eigenvector : forall r : Qc, ~ veq 4 Sw4 (fun i => r * w4 i).
Proof.
  intros r H.
  assert (E : mv 4 S4 Sw4 1%nat = r * (r * w4 1%nat)).
  { rewrite (mv_ext 4 S4 _ _ H 1%nat ltac:(lia)), mv_scal.
    fold Sw4. rewrite H by lia. reflexivity. }
  pose proof (root_w_annihilated 1%nat ltac:(lia)) as A. unfold zerov in A.
  fold Sw4 in A. rewrite E, w4_1 in A.
  assert (Z : (r * r - qz 2) * qz (-2) = 0) by (rewrite <- A; ring).
  destruct (Qcmult_integral _ _ Z) as [Z1|Z1].
  - apply (no_Qc_sqrt2 r).
    transitivity (r * r - qz 2 + qz 2); [ring|]. rewrite Z1. ring.
  - revert Z1. apply Qceqb_false. vm_compute. reflexivity.
Qed.

(** The two-dimensional sector W = span{w, Sw}: S w = 0 w + 1 Sw and S(Sw) = 2 w + 0 Sw,
    so in the basis (w, Sw) the shifted operator is S_W = [[0,2],[1,0]]. *)
Definition SW : mat := fun i j =>
  match i, j with
  | O, S O => qz 2
  | S O, O => 1
  | _, _ => 0
  end.

Theorem root_SW_literal : mlist 2 SW = map lits [[0;2];[1;0]]%Z.
Proof.
  unfold mlist, vlist. simpl.
  repeat (f_equal; [apply Qclist_eqb_true; vm_compute; reflexivity|]). reflexivity.
Qed.

Theorem root_sector_invariant :
  veq 4 (mv 4 S4 w4) (fun i => SW 0%nat 0%nat * w4 i + SW 1%nat 0%nat * Sw4 i) /\
  veq 4 (mv 4 S4 Sw4) (fun i => SW 0%nat 1%nat * w4 i + SW 1%nat 1%nat * Sw4 i).
Proof.
  split; apply vlist_veq; apply Qclist_eqb_true; vm_compute; reflexivity.
Qed.

Theorem root_SW_square : meq 2 (mm 2 SW SW) (fun i j => qz 2 * idm i j).
Proof. apply mlist_meq. unfold mlist, vlist. simpl.
  repeat (f_equal; [apply Qclist_eqb_true; vm_compute; reflexivity|]). reflexivity.
Qed.

(** Field elements a I + b S_W. *)
Definition fel (a b : Qc) : mat := fun i j => a * idm i j + b * SW i j.

Theorem root_field_injective : forall a b c d : Qc,
  meq 2 (fel a b) (fel c d) -> a = c /\ b = d.
Proof.
  intros a b c d H.
  pose proof (H 0%nat 0%nat ltac:(lia) ltac:(lia)) as H00.
  pose proof (H 1%nat 0%nat ltac:(lia) ltac:(lia)) as H10.
  unfold fel, idm, SW in H00, H10. simpl in H00, H10.
  split.
  - transitivity (a * 1 + b * 0); [ring|]. rewrite H00. ring.
  - transitivity (a * 0 + b * 1); [ring|]. rewrite H10. ring.
Qed.

Ltac two_by_two :=
  intros i j Hi Hj;
  destruct i as [|[|i]]; [| |lia]; destruct j as [|[|j]]; try lia;
  unfold mm, fel, idm, SW; simpl.

Theorem root_field_product : forall a b c d : Qc,
  meq 2 (mm 2 (fel a b) (fel c d)) (fel (a * c + qz 2 * b * d) (a * d + b * c)).
Proof. intros a b c d. two_by_two; ring. Qed.

Theorem root_field_norm_nonzero : forall a b : Qc,
  ~ (a = 0 /\ b = 0) -> a * a - qz 2 * b * b <> 0.
Proof.
  intros a b Hab N.
  destruct (Qc_eq_dec b 0) as [Hb|Hb].
  - subst b. apply Hab. split; [|reflexivity].
    assert (a * a = 0) by (rewrite <- N; ring).
    destruct (Qcmult_integral _ _ H); assumption.
  - apply (no_Qc_sqrt2 (a / b)).
    transitivity ((a * a - qz 2 * b * b) / (b * b) + qz 2).
    + field. exact Hb.
    + rewrite N. field. exact Hb.
Qed.

Theorem root_field_inverse : forall a b : Qc,
  ~ (a = 0 /\ b = 0) ->
  let N := a * a - qz 2 * b * b in
  meq 2 (mm 2 (fel a b) (fel (a / N) (- b / N))) idm /\
  meq 2 (mm 2 (fel (a / N) (- b / N)) (fel a b)) idm.
Proof.
  intros a b Hab N. pose proof (root_field_norm_nonzero a b Hab) as HN. fold N in HN.
  unfold N in *. split; two_by_two; field; exact HN.
Qed.

(** Source embedding (tex 120). *)
Definition Lm2 : mat := shiftm L4 (qz 2).

Theorem root_source_embedding :
  vlist 4 (mv 4 L4 (mv 4 Lm2 e0)) = lits [0;-1;1;0]%Z /\
  vlist 4 (mv 4 Lm2 (mv 4 L4 (mv 4 Lm2 e0))) = lits [1;-1;1;-1]%Z.
Proof. split; apply Qclist_eqb_true; vm_compute; reflexivity. Qed.

(** The same vectors are the images of w and Sw under the Krylov map V (cf. the check script). *)
Definition V4 : mat := fun i j => vpow 4 L4 j e0 i.

Theorem root_source_embedding_krylov :
  vlist 4 (mv 4 V4 w4) = lits [0;-1;1;0]%Z /\ vlist 4 (mv 4 V4 Sw4) = lits [1;-1;1;-1]%Z.
Proof. split; apply Qclist_eqb_true; vm_compute; reflexivity. Qed.
