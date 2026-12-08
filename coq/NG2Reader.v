(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee *)
(* SPDX-License-Identifier: MIT *)
(** * General results: ordered acquisition (R0 of thm:recon) and thm:reader.

    thm:recon carrier lines quoted for the fragment proved here:
      tex 41: "Fix $n\ge1$, $A=A^T\in\Q^{n\times n}$ and $x\in\Q^n$. Set $v_j=A^jx$ and
               $m_k=x^TA^kx$ for the required finite indices. Starting with an empty
               record, append two rational values at each of $n$ ticks:"
      tex 43: "T=(v_j^Tv_j,\ v_j^TAv_j)_{j=0}^{n-1} =(m_0,m_1,\ldots,m_{2n-1})."
      tex 49: "Given only $n$ and a record acquired by \eqref{eq:tape}, one can recover the
               unique monic polynomial $p$ of least degree with $p(A)x=0$. ..."
    Only R0 (the acquisition identity tex 43, for every n and every symmetric A) is
    proved in general here; see STATUS.md for R1-R5.

    thm:reader carrier, tex 78-83:
      "Under the symmetric setting of Section 1, fix known $\beta,\gamma\in\Q$,
       $\gamma\ne0$. For the prescribed recurrence
       X_{-1}=0, X_0=x, X_{j+1}=(\beta I+\gamma A)X_j-X_{j-1},
       the $2n$ scalars $y_j=x^TX_j$, $0\le j<2n$, determine $T$ and hence the
       reconstruction in Theorem~\ref{thm:recon}. For $x=e_i$, these are readings of
       coordinate $i$ alone."
    tex 90: "The diagonal coefficients are nonzero. By symmetry the recovered moments
       equal the ordered quadratic record in \eqref{eq:tape}. The inversion itself does
       not require symmetry; the identification with that record and
       Theorem~\ref{thm:recon} do. The decoder requires no vector observations." *)

From Coq Require Import QArith Qcanon List Arith Lia ZArith.
Import ListNotations.
From NG2 Require Import NG2Base.
Open Scope Qc_scope.

(** ** Finite-sum algebra *)
Lemma sumf_S : forall m f, sumf (S m) f = sumf m f + f m.
Proof. reflexivity. Qed.

Lemma sumf_scal_r : forall n c f, sumf n f * c = sumf n (fun i => f i * c).
Proof. induction n; simpl; intros; [ring|]. rewrite <- IHn. ring. Qed.

Lemma sumf_delta : forall N m g, (m < N)%nat ->
  sumf N (fun k => (if Nat.eqb k m then 1 else 0) * g k) = g m.
Proof.
  induction N; intros m g H; [lia|]. simpl.
  destruct (Nat.eq_dec m N) as [->|Hne].
  - rewrite Nat.eqb_refl. rewrite sumf_zero; [ring|].
    intros i Hi. destruct (Nat.eqb_spec i N); [lia|ring].
  - rewrite IHN by lia. destruct (Nat.eqb_spec N m); [lia|ring].
Qed.

(** Linearity of [dot] in its second argument over a finite combination. *)
Lemma dot_sumf : forall n u N (c : nat -> Qc) (P : nat -> vec),
  dot n u (fun i => sumf N (fun k => c k * P k i)) = sumf N (fun k => c k * dot n u (P k)).
Proof.
  intros. unfold dot.
  transitivity (sumf n (fun l => sumf N (fun k => u l * (c k * P k l)))).
  { apply sumf_ext. intros l _. rewrite <- sumf_scal_l. reflexivity. }
  rewrite sumf_swap. apply sumf_ext. intros k _.
  rewrite <- sumf_scal_l. apply sumf_ext. intros. ring.
Qed.

Lemma mv_ext' : forall n A u v i, veq n u v -> mv n A u i = mv n A v i.
Proof.
  unfold veq, mv, dot. intros n A u v i H. apply sumf_ext. intros k Hk.
  rewrite H by exact Hk. reflexivity.
Qed.

(** e_i coordinate lemma: [e_i^T v = v_i]. *)
Theorem dot_unit_l : forall n i v, (i < n)%nat -> dot n (unitv i) v = v i.
Proof. intros. unfold dot, unitv. apply sumf_delta. exact H. Qed.

(** ** R0: the ordered acquisition record equals the moment list (A = A^T) *)
Lemma dot_mv_sym : forall n A u w, symmetric n A ->
  dot n u (mv n A w) = dot n (mv n A u) w.
Proof.
  intros n A u w HS. unfold dot, mv, dot.
  transitivity (sumf n (fun i => sumf n (fun k => u i * (A i k * w k)))).
  { apply sumf_ext. intros i _. rewrite <- sumf_scal_l. reflexivity. }
  rewrite sumf_swap. apply sumf_ext. intros k Hk.
  rewrite sumf_scal_r. apply sumf_ext. intros i Hi.
  rewrite (HS i k Hi Hk). ring.
Qed.

Lemma dot_vpow : forall n A x, symmetric n A ->
  forall j k, dot n (vpow n A j x) (vpow n A k x) = moment n A x (j + k).
Proof.
  intros n A x HS j. induction j; intros k.
  - reflexivity.
  - change (vpow n A (S j) x) with (mv n A (vpow n A j x)).
    rewrite <- dot_mv_sym by exact HS.
    change (mv n A (vpow n A k x)) with (vpow n A (S k) x).
    rewrite IHj. f_equal. lia.
Qed.

Lemma flat_map_pairs : forall (g : nat -> Qc) m s,
  flat_map (fun j => [g (j + j)%nat; g (j + S j)%nat]) (seq s m) = map g (seq (s + s) (2 * m)).
Proof.
  intros g m. induction m; intros s; [reflexivity|].
  replace (2 * S m)%nat with (S (S (2 * m))) by lia.
  simpl. rewrite IHm.
  replace (S s + S s)%nat with (S (S (s + s))) by lia.
  replace (s + S s)%nat with (S (s + s)) by lia. reflexivity.
Qed.

(** R0 (tex 43), proved for every dimension n and every symmetric A, x. *)
Theorem acquire_moments : forall n A x, symmetric n A -> acquire n A x = moments n A x.
Proof.
  intros n A x HS. unfold acquire, moments.
  rewrite (flat_map_ext _ (fun j => [moment n A x (j + j); moment n A x (j + S j)])).
  - rewrite flat_map_pairs. reflexivity.
  - intros j. rewrite (dot_vpow n A x HS j j).
    change (mv n A (vpow n A j x)) with (vpow n A (S j) x).
    rewrite (dot_vpow n A x HS j (S j)). reflexivity.
Qed.

(** ** thm:reader *)
Section Reader.
  Variables (n : nat) (A : mat) (beta gamma : Qc) (x : vec).

  (** The prescribed recurrence from the full initial state (X_{-1}, X_0) = (0, x). *)
  Fixpoint Xpair (j : nat) : vec * vec :=
    match j with
    | O => (zerov, x)
    | S j' => let pc := Xpair j' in
              (snd pc, fun i => beta * snd pc i + gamma * mv n A (snd pc) i - fst pc i)
    end.
  Definition Xprev (j : nat) : vec := fst (Xpair j).
  Definition Xcur (j : nat) : vec := snd (Xpair j).

  (** The 2n scalar readings [y_j = x^T X_j]. *)
  Definition readings : list Qc := map (fun j => dot n x (Xcur j)) (seq 0 (2 * n)).
End Reader.

Theorem reader_initial_state : forall n A beta gamma x,
  Xprev n A beta gamma x 0 = zerov /\ Xcur n A beta gamma x 0 = x.
Proof. split; reflexivity. Qed.

Theorem reader_step : forall n A beta gamma x j i,
  Xcur n A beta gamma x (S j) i =
  beta * Xcur n A beta gamma x j i + gamma * mv n A (Xcur n A beta gamma x j) i
  - Xprev n A beta gamma x j i.
Proof. reflexivity. Qed.

(** Coefficients of [F_j(t) = sum_i f_{ji} t^i], [F_{-1}=0], [F_0=1],
    [F_{j+1} = (beta + gamma t) F_j - F_{j-1}]; computed from (beta, gamma) only. *)
Definition shiftc (c : nat -> Qc) (i : nat) : Qc := match i with O => 0 | S i' => c i' end.
Fixpoint fpair (beta gamma : Qc) (j : nat) : (nat -> Qc) * (nat -> Qc) :=
  match j with
  | O => (fun _ => 0, fun i => if Nat.eqb i 0 then 1 else 0)
  | S j' => let pc := fpair beta gamma j' in
            (snd pc, fun i => beta * snd pc i + gamma * shiftc (snd pc) i - fst pc i)
  end.
Definition fprev beta gamma j := fst (fpair beta gamma j).
Definition fcur beta gamma j := snd (fpair beta gamma j).

Lemma f_degree : forall beta gamma j,
  (forall i, (j < i)%nat -> fcur beta gamma j i = 0) /\
  (forall i, (j <= i)%nat -> fprev beta gamma j i = 0).
Proof.
  intros beta gamma j. induction j as [|j [IHc IHp]].
  - split; intros i Hi; unfold fcur, fprev; simpl; [|reflexivity].
    destruct i; [lia|reflexivity].
  - split; intros i Hi.
    + unfold fcur. simpl. fold (fcur beta gamma j) (fprev beta gamma j).
      rewrite IHc, IHp by lia. destruct i as [|i]; [lia|]. simpl.
      rewrite IHc by lia. ring.
    + unfold fprev. simpl. apply IHc. lia.
Qed.

Lemma f_diagonal : forall beta gamma j, fcur beta gamma j j = Qcpower gamma j.
Proof.
  intros beta gamma j. induction j.
  - reflexivity.
  - unfold fcur. simpl. fold (fcur beta gamma j) (fprev beta gamma j).
    rewrite IHj. rewrite (proj1 (f_degree beta gamma j)) by lia.
    rewrite (proj2 (f_degree beta gamma j)) by lia. ring.
Qed.

(** Finite induction: [X_j = F_j(A) x], as a combination of [A^k x] with [k < N]. *)
Lemma X_expansion : forall n A beta gamma x j N, (j < N)%nat -> forall i,
  Xprev n A beta gamma x j i = sumf N (fun k => fprev beta gamma j k * vpow n A k x i) /\
  Xcur n A beta gamma x j i = sumf N (fun k => fcur beta gamma j k * vpow n A k x i).
Proof.
  intros n A beta gamma x j. induction j as [|j IH]; intros N HN i.
  - split.
    + unfold Xprev, fprev. simpl. symmetry. apply sumf_zero. intros. unfold zerov. ring.
    + unfold Xcur, fcur. simpl. symmetry. apply (sumf_delta N 0 (fun k => vpow n A k x i)). lia.
  - assert (IHc : forall i, Xcur n A beta gamma x j i =
                   sumf N (fun k => fcur beta gamma j k * vpow n A k x i))
      by (intros; apply (IH N ltac:(lia))).
    assert (IHp : forall i, Xprev n A beta gamma x j i =
                   sumf N (fun k => fprev beta gamma j k * vpow n A k x i))
      by (intros; apply (IH N ltac:(lia))).
    split.
    + unfold Xprev at 1. simpl. fold (Xcur n A beta gamma x j).
      unfold fprev. simpl. fold (fcur beta gamma j). apply IHc.
    + rewrite reader_step.
      assert (Mv : mv n A (Xcur n A beta gamma x j) i =
                   sumf N (fun k => fcur beta gamma j k * dot n (A i) (vpow n A k x))).
      { rewrite (mv_ext' n A _ (fun i' => sumf N (fun k => fcur beta gamma j k * vpow n A k x i')) i)
          by (intros i' _; apply IHc).
        unfold mv at 1. apply dot_sumf. }
      rewrite Mv.
      assert (Sh : sumf N (fun k => fcur beta gamma j k * dot n (A i) (vpow n A k x)) =
                   sumf N (fun k => shiftc (fcur beta gamma j) k * vpow n A k x i)).
      { destruct N as [|N]; [lia|].
        transitivity (sumf (S (S N)) (fun k => match k with O => 0
                         | S k' => fcur beta gamma j k' * vpow n A (S k') x i end)).
        { rewrite (sumf_shift (S N)). reflexivity. }
        rewrite sumf_S. rewrite (proj1 (f_degree beta gamma j) N) by lia.
        rewrite (sumf_ext (S N) _ (fun k => shiftc (fcur beta gamma j) k * vpow n A k x i)).
        - ring.
        - intros k _. destruct k; simpl; [ring|reflexivity]. }
      rewrite Sh, IHc, IHp, <- !sumf_scal_l, <- sumf_add, <- sumf_sub.
      apply sumf_ext. intros k _.
      change (fcur beta gamma (S j) k) with (beta * fcur beta gamma j k + gamma * shiftc (fcur beta gamma j) k - fprev beta gamma j k). ring.
Qed.

Lemma reading_expansion : forall n A beta gamma x j,
  dot n x (Xcur n A beta gamma x j) =
  sumf j (fun k => fcur beta gamma j k * moment n A x k) + Qcpower gamma j * moment n A x j.
Proof.
  intros.
  transitivity (dot n x (fun l => sumf (S j) (fun k => fcur beta gamma j k * vpow n A k x l))).
  { unfold dot. apply sumf_ext. intros l _.
    rewrite (proj2 (X_expansion n A beta gamma x j (S j) ltac:(lia) l)). reflexivity. }
  rewrite dot_sumf, sumf_S, f_diagonal. reflexivity.
Qed.

(** The decoder: sees only (beta, gamma, n, y). Successive triangular inversion
    [m_j = gamma^{-j} (y_j - sum_{i<j} f_{ji} m_i)]. *)
Fixpoint mdec (beta gamma : Qc) (y : list Qc) (j : nat) : list Qc :=
  match j with
  | O => []
  | S j' => let ms := mdec beta gamma y j' in
            ms ++ [(nth j' y 0 - sumf j' (fun i => fcur beta gamma j' i * nth i ms 0))
                   / Qcpower gamma j']
  end.
Definition reader_decode (beta gamma : Qc) (n : nat) (y : list Qc) : list Qc :=
  mdec beta gamma y (2 * n).

Lemma Qcpower_nonzero : forall g j, g <> 0 -> Qcpower g j <> 0.
Proof.
  intros g j Hg. induction j; simpl.
  - apply Qceqb_false. reflexivity.
  - intros E. destruct (Qcmult_integral _ _ E); contradiction.
Qed.

(** thm:reader, inversion part: for every A (no symmetry), every beta and every
    gamma <> 0, the decoder returns [x^T A^j x] for [j < 2n]. *)
Theorem reader_inverts : forall n A x beta gamma, gamma <> 0 ->
  reader_decode beta gamma n (readings n A beta gamma x) = moments n A x.
Proof.
  intros n A x beta gamma Hg. unfold reader_decode, moments.
  assert (G : forall j, (j <= 2 * n)%nat ->
            mdec beta gamma (readings n A beta gamma x) j = map (moment n A x) (seq 0 j)).
  { induction j as [|j IH]; intros Hj; [reflexivity|].
    simpl mdec. rewrite IH by lia. rewrite seq_S, map_app. f_equal. simpl. f_equal.
    unfold readings. rewrite (nth_map_seq _ _ (2 * n) j 0) by lia.
    rewrite reading_expansion.
    rewrite (sumf_ext j (fun i => fcur beta gamma j i * nth i (map (moment n A x) (seq 0 j)) 0)
               (fun i => fcur beta gamma j i * moment n A x i))
      by (intros i Hi; rewrite (nth_map_seq _ _ j i 0 Hi); reflexivity).
    field. apply Qcpower_nonzero. exact Hg. }
  apply G. lia.
Qed.

(** thm:reader, identification part (tex 90): under A = A^T the decoded list is the
    ordered quadratic record T of tex 43. *)
Theorem reader_symmetric : forall n A x beta gamma, symmetric n A -> gamma <> 0 ->
  reader_decode beta gamma n (readings n A beta gamma x) = acquire n A x.
Proof.
  intros. rewrite reader_inverts by assumption. symmetry. apply acquire_moments. assumption.
Qed.

(** For x = e_i the readings are readings of coordinate i alone. *)
Theorem reader_coordinate : forall n A beta gamma i, (i < n)%nat ->
  readings n A beta gamma (unitv i) =
  map (fun j => Xcur n A beta gamma (unitv i) j i) (seq 0 (2 * n)).
Proof.
  intros. unfold readings. apply map_ext. intros j. apply dot_unit_l. exact H.
Qed.
