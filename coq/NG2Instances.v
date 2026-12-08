(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee *)
(* SPDX-License-Identifier: MIT *)
(** * Liveness instances of the general theorems (acquire_moments, reader_inverts,
    reader_symmetric) and of the (n, T) decoder, at the fixtures of the check script:
    P4 (d = n = 4), zero seed, K3 Laplacian (d = 2 < 3), n = 1, and the non-integral
    rational isometry fixture U = [[3/5,-4/5],[4/5,3/5]], B = U A U^T, x = U e_0.
    The reader is run at two distinct (beta, gamma). All literals are computed by
    vm_compute and compared exactly. *)

From Coq Require Import QArith Qcanon List Arith Lia ZArith.
Import ListNotations.
From NG2 Require Import NG2Base NG2Root NG2Obstruct NG2Reader NG2Recon.
Open Scope Qc_scope.

Definition beta1 : Qc := Q2Qc (15 # 8).   (* 2 - 1/(2n) at n = 4, as in the script *)
Definition gamma1 : Qc := Q2Qc ((-1) # 8). (* -1/(2n) at n = 4 *)
Definition beta2 : Qc := 0.
Definition gamma2 : Qc := Q2Qc (3 # 1).

Lemma gamma1_nz : gamma1 <> 0.
Proof. apply Qceqb_false. vm_compute. reflexivity. Qed.
Lemma gamma2_nz : gamma2 <> 0.
Proof. apply Qceqb_false. vm_compute. reflexivity. Qed.

(** ** P4, d = n = 4 *)
Theorem inst_P4_R0 : acquire 4 L4 e0 = moments 4 L4 e0.
Proof. exact (acquire_moments 4 L4 e0 root_L4_symmetric). Qed.

Theorem inst_P4_reader : forall b g, g <> 0 -> reader_decode b g 4 (readings 4 L4 b g e0) = T_P4.
Proof. intros b g Hg. rewrite reader_symmetric by (exact root_L4_symmetric || exact Hg).
  exact root_record. Qed.

Theorem inst_P4_reader_computed :
  reader_decode beta1 gamma1 4 (readings 4 L4 beta1 gamma1 e0) = T_P4 /\
  reader_decode beta2 gamma2 4 (readings 4 L4 beta2 gamma2 e0) = T_P4.
Proof. split; apply Qclist_eqb_true; vm_compute; reflexivity. Qed.

(** ** Zero seed: p = 1, d = 0 *)
Theorem inst_zero_R0 : acquire 4 L4 zerov = moments 4 L4 zerov.
Proof. exact (acquire_moments 4 L4 zerov root_L4_symmetric). Qed.

Theorem inst_zero_literals :
  acquire 4 L4 zerov = lits [0;0;0;0;0;0;0;0]%Z /\ dec_d 4 (acquire 4 L4 zerov) = 0%nat /\
  dec_p 4 (acquire 4 L4 zerov) = [1].
Proof.
  split; [apply Qclist_eqb_true; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. apply Qclist_eqb_true. vm_compute. reflexivity.
Qed.

Theorem inst_zero_reader :
  reader_decode beta1 gamma1 4 (readings 4 L4 beta1 gamma1 zerov) = acquire 4 L4 zerov.
Proof. apply reader_symmetric; [exact root_L4_symmetric|exact gamma1_nz]. Qed.

(** ** K3 Laplacian with e_0: rank-deficient, d = 2 < n = 3, p = t(t-3) *)
Definition K3 : mat := mkmat [[2;-1;-1];[-1;2;-1];[-1;-1;2]]%Z.

Theorem inst_K3_symmetric : symmetric 3 K3.
Proof. apply symb_true. vm_compute. reflexivity. Qed.

Theorem inst_K3_R0 : acquire 3 K3 e0 = moments 3 K3 e0.
Proof. exact (acquire_moments 3 K3 e0 inst_K3_symmetric). Qed.

Theorem inst_K3_literals :
  acquire 3 K3 e0 = lits [1;2;6;18;54;162]%Z /\ dec_d 3 (acquire 3 K3 e0) = 2%nat /\
  dec_p 3 (acquire 3 K3 e0) = lits [0;-3;1]%Z.
Proof.
  split; [apply Qclist_eqb_true; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. apply Qclist_eqb_true. vm_compute. reflexivity.
Qed.

Theorem inst_K3_reader :
  reader_decode beta2 gamma2 3 (readings 3 K3 beta2 gamma2 e0) = acquire 3 K3 e0.
Proof. apply reader_symmetric; [exact inst_K3_symmetric|exact gamma2_nz]. Qed.

(** ** n = 1: A = [[3]], x = (2): T = (4, 12), p = t - 3 *)
Definition A1 : mat := mkmat [[3]]%Z.
Definition x1 : vec := mkvec [2]%Z.

Theorem inst_n1_symmetric : symmetric 1 A1.
Proof. apply symb_true. vm_compute. reflexivity. Qed.

Theorem inst_n1_literals :
  acquire 1 A1 x1 = lits [4;12]%Z /\ dec_p 1 (acquire 1 A1 x1) = lits [-3;1]%Z /\
  acquire 1 A1 x1 = moments 1 A1 x1.
Proof.
  split; [apply Qclist_eqb_true; vm_compute; reflexivity|].
  split; [apply Qclist_eqb_true; vm_compute; reflexivity|].
  exact (acquire_moments 1 A1 x1 inst_n1_symmetric).
Qed.

Theorem inst_n1_reader :
  reader_decode beta1 gamma1 1 (readings 1 A1 beta1 gamma1 x1) = acquire 1 A1 x1.
Proof. apply reader_symmetric; [exact inst_n1_symmetric|exact gamma1_nz]. Qed.

(** ** Non-integral rational isometry fixture *)
Definition qq (a : Z) (b : positive) : Qc := Q2Qc (a # b).
Definition Uiso : mat := fun i j =>
  match i, j with
  | O, O => qq 3 5 | O, S O => qq (-4) 5 | S O, O => qq 4 5 | S O, S O => qq 3 5 | _, _ => 0
  end.
Definition Biso : mat := mm 2 (mm 2 Uiso Aord) (trm Uiso).
Definition xiso : vec := mv 2 Uiso x2.

Theorem inst_iso_orthogonal : mlist 2 (mm 2 (trm Uiso) Uiso) = mlist 2 idm.
Proof.
  unfold mlist, vlist. simpl.
  repeat (f_equal; try (apply Qclist_eqb_true; vm_compute; reflexivity)).
Qed.

Theorem inst_iso_symmetric : symmetric 2 Biso.
Proof. apply symb_true. vm_compute. reflexivity. Qed.

Theorem inst_iso_literals :
  mlist 2 Biso = [[qq 8 25; qq (-31) 25]; [qq (-31) 25; qq 42 25]] /\
  acquire 2 Biso xiso = acquire 2 Aord x2 /\
  acquire 2 Biso xiso = lits [1;0;1;2]%Z /\
  dec_p 2 (acquire 2 Biso xiso) = lits [-1;-2;1]%Z.
Proof.
  split.
  { unfold mlist, vlist. simpl.
    repeat (f_equal; try (apply Qclist_eqb_true; vm_compute; reflexivity)). }
  split; [apply Qclist_eqb_true; vm_compute; reflexivity|].
  split; apply Qclist_eqb_true; vm_compute; reflexivity.
Qed.

Theorem inst_iso_R0 : acquire 2 Biso xiso = moments 2 Biso xiso.
Proof. exact (acquire_moments 2 Biso xiso inst_iso_symmetric). Qed.

Theorem inst_iso_reader :
  reader_decode beta2 gamma2 2 (readings 2 Biso beta2 gamma2 xiso) = acquire 2 Biso xiso.
Proof. apply reader_symmetric; [exact inst_iso_symmetric|exact gamma2_nz]. Qed.

(** ** Reader without symmetry (skew J): the decoder returns the true moments,
    which differ from the quadratic record (tex 90, 152). *)
Theorem inst_skew_reader :
  reader_decode beta1 gamma1 2 (readings 2 Jskew beta1 gamma1 x2) = lits [1;0;-1;0]%Z.
Proof. rewrite reader_inverts by exact gamma1_nz. exact (proj1 sym_J_moments). Qed.

(** ** thm:recon R5 (general theorem [recon_R5]) at the fixtures. *)
Theorem inst_zero_R5 : dec_d 4 (acquire 4 L4 zerov) = O /\ dec_p 4 (acquire 4 L4 zerov) = [1].
Proof.
  destruct (recon_R5 4 L4 zerov ltac:(lia)) as [H1 H2].
  assert (Z : veq 4 zerov zerov) by (intros i _; reflexivity).
  split; [apply H1 | apply H2]; exact Z.
Qed.

Theorem inst_P4_R5 : dec_d 4 (acquire 4 L4 e0) <> O.
Proof. apply (recon_R5_nonzero 4 L4 e0 0); [lia | apply Qceqb_false; reflexivity]. Qed.

Theorem inst_K3_R5 : dec_d 3 (acquire 3 K3 e0) <> O.
Proof. apply (recon_R5_nonzero 3 K3 e0 0); [lia | apply Qceqb_false; reflexivity]. Qed.

Theorem inst_n1_R5 : dec_d 1 (acquire 1 A1 x1) <> O.
Proof. apply (recon_R5_nonzero 1 A1 x1 0); [lia | apply Qceqb_false; reflexivity]. Qed.

Theorem inst_iso_R5 : dec_d 2 (acquire 2 Biso xiso) <> O.
Proof. apply (recon_R5_nonzero 2 Biso xiso 0); [lia | apply Qceqb_false; vm_compute; reflexivity]. Qed.
