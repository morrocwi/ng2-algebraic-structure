(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee *)
(* SPDX-License-Identifier: MIT *)
(** * Propositions prop:order and prop:sym (exact counterexamples).

    prop:order, tex 124:
      "Neither the sum nor the unordered multiset of the records in \eqref{eq:tape}
       determines the cyclic polynomial on the symmetric carrier, even for fixed
       dimension and seed."
    prop:sym, tex 144:
      "If symmetry is dropped and the acquisition retains $(v_j^Tv_j,v_j^TAv_j)$,
       the reconstruction guarantee fails."
    Polynomials are the coefficient lists of the monic polynomial, constant first;
    [least_monic_annih n A x cs] says [cs ++ [1]] is the unique least-degree monic
    annihilator of [x] (NG2Base). *)

From Coq Require Import QArith Qcanon List Arith Lia ZArith Permutation.
Import ListNotations.
From NG2 Require Import NG2Base NG2Root.
Open Scope Qc_scope.

(** ** Least-degree monic annihilators in dimension 2 for a cyclic seed *)

Definition cyclic2 (A : mat) (x : vec) : Prop :=
  forall a b, veq 2 (fun i => a * x i + b * mv 2 A x i) zerov -> a = 0 /\ b = 0.

Lemma cyclic2_from_minor : forall A x,
  x 0%nat * mv 2 A x 1%nat - x 1%nat * mv 2 A x 0%nat <> 0 -> cyclic2 A x.
Proof.
  intros A x D a b H.
  pose proof (H 0%nat ltac:(lia)) as H0. pose proof (H 1%nat ltac:(lia)) as H1.
  exact (indep2 _ _ _ _ a b D H0 H1).
Qed.

Lemma pvec_0 : forall n A x i, pvec n A [1] x i = x i.
Proof. intros. unfold pvec. simpl. ring. Qed.

Lemma pvec_1 : forall n A x c i, pvec n A [c; 1] x i = c * x i + mv n A x i.
Proof. intros. unfold pvec. simpl. ring. Qed.

Lemma pvec_2 : forall n A x c0 c1 i,
  pvec n A [c0; c1; 1] x i = c0 * x i + c1 * mv n A x i + mv n A (mv n A x) i.
Proof. intros. unfold pvec. simpl. ring. Qed.

(** If [x] is cyclic in dimension 2 and [cs = [c0; c1]] annihilates, it is the unique
    least-degree monic annihilator. *)
Lemma least_annih_2 : forall A x c0 c1,
  cyclic2 A x -> monic_annih 2 A x [c0; c1] -> least_monic_annih 2 A x [c0; c1].
Proof.
  intros A x c0 c1 Cy H. split; [exact H|]. split.
  - intros cs' H'. destruct cs' as [|d0 [|d1 r]]; simpl; try lia.
    + exfalso. destruct (Cy 1 0) as [E _].
      { intros i Hi. specialize (H' i Hi). unfold zerov in *.
        simpl in H'. rewrite pvec_0 in H'. rewrite H'. ring. }
      discriminate E.
    + exfalso. destruct (Cy d0 1) as [_ E].
      { intros i Hi. specialize (H' i Hi). unfold zerov in *.
        simpl in H'. rewrite pvec_1 in H'. rewrite <- H'. ring. }
      discriminate E.
  - intros cs' H' Hl. destruct cs' as [|d0 [|d1 [|]]]; simpl in Hl; try lia.
    destruct (Cy (d0 - c0) (d1 - c1)) as [E0 E1].
    { intros i Hi. pose proof (H i Hi) as Hi1. pose proof (H' i Hi) as Hi2.
      unfold zerov in *. simpl in Hi1, Hi2. rewrite pvec_2 in Hi1, Hi2.
      transitivity ((d0 * x i + d1 * mv 2 A x i + mv 2 A (mv 2 A x) i)
                    - (c0 * x i + c1 * mv 2 A x i + mv 2 A (mv 2 A x) i)); [ring|].
      rewrite Hi1, Hi2. ring. }
    f_equal; [|f_equal].
    + transitivity (d0 - c0 + c0); [ring|]. rewrite E0. ring.
    + transitivity (d1 - c1 + c1); [ring|]. rewrite E1. ring.
Qed.

Definition x2 : vec := unitv 0.

(** ** prop:order *)
Definition Aord : mat := mkmat [[0;1];[1;2]]%Z.
Definition Bord : mat := mkmat [[1;1];[1;-3]]%Z.
Definition TA : list Qc := acquire 2 Aord x2.
Definition TB : list Qc := acquire 2 Bord x2.
Definition pA : list Qc := lits [-1;-2]%Z.   (* t^2 - 2t - 1 *)
Definition pB : list Qc := lits [-4;2]%Z.    (* t^2 + 2t - 4 *)

Theorem order_symmetric : symmetric 2 Aord /\ symmetric 2 Bord.
Proof. split; apply symb_true; vm_compute; reflexivity. Qed.

Theorem order_records : TA = lits [1;0;1;2]%Z /\ TB = lits [1;1;2;0]%Z.
Proof. split; apply Qclist_eqb_true; vm_compute; reflexivity. Qed.

Theorem order_cyclic : cyclic2 Aord x2 /\ cyclic2 Bord x2.
Proof. split; apply cyclic2_from_minor; apply Qceqb_false; vm_compute; reflexivity. Qed.

Theorem order_polynomials :
  least_monic_annih 2 Aord x2 pA /\ least_monic_annih 2 Bord x2 pB.
Proof.
  split; apply least_annih_2; try apply order_cyclic;
    apply vlist_veq; apply Qclist_eqb_true; vm_compute; reflexivity.
Qed.

(** The general decoder on the two records returns the same polynomials. *)
Theorem order_decoded : dec_p 2 TA = pA ++ [1] /\ dec_p 2 TB = pB ++ [1].
Proof. split; apply Qclist_eqb_true; vm_compute; reflexivity. Qed.

Fixpoint sumlist (l : list Qc) : Qc := match l with [] => 0 | a :: r => a + sumlist r end.

Theorem order_sums : sumlist TA = qz 4 /\ sumlist TB = qz 4.
Proof. split; apply Qceqb_true; vm_compute; reflexivity. Qed.

Theorem order_multiset : Permutation TA TB.
Proof.
  destruct order_records as [-> ->]. unfold lits. simpl.
  apply perm_skip. exact (Permutation_cons_append [qz 1; qz 2] (qz 0)).
Qed.

Theorem order_polys_differ : pA <> pB.
Proof.
  intros E. apply (f_equal (fun l => nth 0 l 0)) in E.
  revert E. apply Qceqb_false. vm_compute. reflexivity.
Qed.

(** No function of the sum is correct on both inputs. *)
Theorem order_no_sum_decoder :
  ~ exists f : Qc -> list Qc, f (sumlist TA) = pA /\ f (sumlist TB) = pB.
Proof.
  intros [f [HA HB]]. destruct order_sums as [SA SB].
  rewrite SA in HA. rewrite SB in HB. apply order_polys_differ. congruence.
Qed.

(** No permutation-invariant function of the record is correct on both inputs. *)
Theorem order_no_multiset_decoder :
  ~ exists g : list Qc -> list Qc,
      (forall l l', Permutation l l' -> g l = g l') /\ g TA = pA /\ g TB = pB.
Proof.
  intros [g [Hg [HA HB]]]. apply order_polys_differ.
  rewrite <- HA, <- HB. apply Hg, order_multiset.
Qed.

(** ** prop:sym *)
Definition Asym : mat := mkmat [[0;1];[1;0]]%Z.
Definition Jskew : mat := mkmat [[0;-1];[1;0]]%Z.
Definition pAs : list Qc := lits [-1;0]%Z.   (* t^2 - 1 *)
Definition pJ : list Qc := lits [1;0]%Z.     (* t^2 + 1 *)

Theorem sym_A_symmetric : symmetric 2 Asym.
Proof. apply symb_true; vm_compute; reflexivity. Qed.

Theorem sym_J_not_symmetric : ~ symmetric 2 Jskew.
Proof.
  intros H. specialize (H 0%nat 1%nat ltac:(lia) ltac:(lia)). revert H.
  apply Qceqb_false. vm_compute. reflexivity.
Qed.

Theorem sym_records :
  acquire 2 Asym x2 = lits [1;0;1;0]%Z /\ acquire 2 Jskew x2 = lits [1;0;1;0]%Z.
Proof. split; apply Qclist_eqb_true; vm_compute; reflexivity. Qed.

Theorem sym_cyclic : cyclic2 Asym x2 /\ cyclic2 Jskew x2.
Proof. split; apply cyclic2_from_minor; apply Qceqb_false; vm_compute; reflexivity. Qed.

Theorem sym_polynomials :
  least_monic_annih 2 Asym x2 pAs /\ least_monic_annih 2 Jskew x2 pJ.
Proof.
  split; apply least_annih_2; try apply sym_cyclic;
    apply vlist_veq; apply Qclist_eqb_true; vm_compute; reflexivity.
Qed.

Theorem sym_polys_differ : pAs <> pJ.
Proof.
  intros E. apply (f_equal (fun l => nth 0 l 0)) in E.
  revert E. apply Qceqb_false. vm_compute. reflexivity.
Qed.

Theorem sym_J_square : meq 2 (mm 2 Jskew Jskew) (fun i j => - idm i j).
Proof.
  apply mlist_meq. unfold mlist, vlist. simpl.
  repeat (f_equal; [apply Qclist_eqb_true; vm_compute; reflexivity|]). reflexivity.
Qed.

Theorem sym_A_square : meq 2 (mm 2 Asym Asym) idm.
Proof.
  apply mlist_meq. unfold mlist, vlist. simpl.
  repeat (f_equal; [apply Qclist_eqb_true; vm_compute; reflexivity|]). reflexivity.
Qed.

Theorem sym_J_moments :
  moments 2 Jskew x2 = lits [1;0;-1;0]%Z /\ moments 2 Jskew x2 <> acquire 2 Jskew x2.
Proof.
  assert (M : moments 2 Jskew x2 = lits [1;0;-1;0]%Z)
    by (apply Qclist_eqb_true; vm_compute; reflexivity).
  split; [exact M|]. rewrite M, (proj2 sym_records). unfold lits. simpl.
  intros E. apply (f_equal (fun l => nth 2 l 0)) in E. revert E. apply Qceqb_false. vm_compute. reflexivity.
Qed.

(** No decoder of the quadratic record is correct on both inputs. *)
Theorem sym_no_decoder :
  ~ exists D : list Qc -> list Qc, D (acquire 2 Asym x2) = pAs /\ D (acquire 2 Jskew x2) = pJ.
Proof.
  intros [D [HA HJ]]. destruct sym_records as [RA RJ].
  rewrite RA in HA. rewrite RJ in HJ. apply sym_polys_differ. congruence.
Qed.
