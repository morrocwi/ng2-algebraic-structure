(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee *)
(* SPDX-License-Identifier: MIT *)
(** * NG2 base: finite rational linear algebra over the normalised rationals [Qc].

    Representation choices (declared, see README):
    - number type: [Qc] (stdlib normalised rationals; Leibniz equality is
      rational equality, so [=] and [<>] below are exact rational (in)equality);
    - a vector of dimension [n] is a function [nat -> Qc] read on indices [< n];
    - an [n x n] matrix is a function [nat -> nat -> Qc] read on indices [< n];
    - a polynomial is the list of its coefficients, constant term first.
    Everything is finite: every sum ranges over an explicit finite index set. *)

From Coq Require Import QArith Qcanon List Arith Lia ZArith.
Import ListNotations.
Open Scope Qc_scope.

(** Integer literals in [Qc]. *)
Definition qz (k : Z) : Qc := Q2Qc (inject_Z k).

(** Exact boolean equality on [Qc] and its specification. *)
Definition Qceqb (a b : Qc) : bool := Qeq_bool (this a) (this b).

Lemma Qceqb_true : forall a b, Qceqb a b = true -> a = b.
Proof. intros a b H. apply Qc_is_canon. apply Qeq_bool_eq. exact H. Qed.

Lemma Qceqb_false : forall a b, Qceqb a b = false -> a <> b.
Proof.
  intros a b H E. subst. unfold Qceqb in H.
  rewrite Qeq_bool_refl in H. discriminate.
Qed.

Fixpoint Qclist_eqb (l1 l2 : list Qc) : bool :=
  match l1, l2 with
  | [], [] => true
  | a :: r1, b :: r2 => Qceqb a b && Qclist_eqb r1 r2
  | _, _ => false
  end.

Lemma Qclist_eqb_true : forall l1 l2, Qclist_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|a r IH]; destruct l2 as [|b s]; simpl; intros H;
    try discriminate; auto.
  apply andb_prop in H as [H1 H2].
  rewrite (Qceqb_true _ _ H1), (IH _ H2). reflexivity.
Qed.

Definition lits (l : list Z) : list Qc := map qz l.

(** ** Finite sums *)
Fixpoint sumf (n : nat) (f : nat -> Qc) : Qc :=
  match n with
  | O => 0
  | S k => sumf k f + f k
  end.

Lemma sumf_ext : forall n f g, (forall i, (i < n)%nat -> f i = g i) ->
  sumf n f = sumf n g.
Proof.
  induction n; simpl; intros f g H; auto.
  rewrite (IHn f g) by (intros; apply H; lia). rewrite H by lia. reflexivity.
Qed.

Lemma sumf_add : forall n f g, sumf n (fun i => f i + g i) = sumf n f + sumf n g.
Proof. induction n; simpl; intros; [ring|]. rewrite IHn. ring. Qed.

Lemma sumf_sub : forall n f g, sumf n (fun i => f i - g i) = sumf n f - sumf n g.
Proof. induction n; simpl; intros; [ring|]. rewrite IHn. ring. Qed.

Lemma sumf_scal_l : forall n c f, sumf n (fun i => c * f i) = c * sumf n f.
Proof. induction n; simpl; intros; [ring|]. rewrite IHn. ring. Qed.

Lemma sumf_zero : forall n f, (forall i, (i < n)%nat -> f i = 0) -> sumf n f = 0.
Proof.
  induction n; simpl; intros f H; auto.
  rewrite IHn by (intros; apply H; lia). rewrite H by lia. ring.
Qed.

Lemma sumf_swap : forall n m (f : nat -> nat -> Qc),
  sumf n (fun i => sumf m (fun k => f i k)) = sumf m (fun k => sumf n (fun i => f i k)).
Proof.
  induction n; simpl; intros m f.
  - symmetry. apply sumf_zero. reflexivity.
  - rewrite IHn. rewrite <- sumf_add. reflexivity.
Qed.

(** Index shift: [sum_{k < S N} h'(k)] where [h' 0 = 0], [h' (S k) = h k]. *)
Lemma sumf_shift : forall N h,
  sumf (S N) (fun k => match k with O => 0 | S k' => h k' end) = sumf N h.
Proof.
  induction N; intros h; simpl.
  - ring.
  - simpl in IHN. rewrite IHN. reflexivity.
Qed.

(** ** Vectors and matrices *)
Definition vec := nat -> Qc.
Definition mat := nat -> nat -> Qc.

Definition dot (n : nat) (u v : vec) : Qc := sumf n (fun k => u k * v k).
Definition mv (n : nat) (A : mat) (v : vec) : vec := fun i => dot n (A i) v.
Definition mm (n : nat) (A B : mat) : mat := fun i j => sumf n (fun k => A i k * B k j).
Definition trm (A : mat) : mat := fun i j => A j i.
Definition idm : mat := fun i j => if Nat.eqb i j then 1 else 0.
Definition unitv (i : nat) : vec := fun k => if Nat.eqb k i then 1 else 0.
Definition zerov : vec := fun _ => 0.

(** Pointwise equality of vectors and matrices on the declared index range. *)
Definition veq (n : nat) (u v : vec) : Prop := forall i, (i < n)%nat -> u i = v i.
Definition meq (n : nat) (A B : mat) : Prop :=
  forall i j, (i < n)%nat -> (j < n)%nat -> A i j = B i j.

Definition symmetric (n : nat) (A : mat) : Prop :=
  forall i j, (i < n)%nat -> (j < n)%nat -> A i j = A j i.

(** Krylov vectors [v_j = A^j x]. *)
Definition vpow (n : nat) (A : mat) (j : nat) (x : vec) : vec := Nat.iter j (mv n A) x.

(** Moments [m_k = x^T A^k x]. *)
Definition moment (n : nat) (A : mat) (x : vec) (k : nat) : Qc := dot n x (vpow n A k x).

(** The ordered acquisition record (tex 43): at tick [j] append
    [v_j^T v_j] and [v_j^T A v_j]. *)
Definition acquire (n : nat) (A : mat) (x : vec) : list Qc :=
  flat_map (fun j => let v := vpow n A j x in [dot n v v; dot n v (mv n A v)]) (seq 0 n).

(** The moment list [(m_0, ..., m_{2n-1})]. *)
Definition moments (n : nat) (A : mat) (x : vec) : list Qc :=
  map (moment n A x) (seq 0 (2 * n)).

(** Linear combinations [sum_{k<N} c_k * A^k x] (polynomial in [A] applied to [x]). *)
Definition pvec (n : nat) (A : mat) (c : list Qc) (x : vec) : vec :=
  fun i => sumf (length c) (fun k => nth k c 0 * vpow n A k x i).

(** A monic annihilator with lower coefficients [cs] = (c_0, ..., c_{k-1}):
    [A^k x + sum_{i<k} c_i A^i x = 0]. *)
Definition monic_annih (n : nat) (A : mat) (x : vec) (cs : list Qc) : Prop :=
  veq n (pvec n A (cs ++ [1]) x) zerov.

(** [cs ++ [1]] is the unique monic annihilator of least degree. *)
Definition least_monic_annih (n : nat) (A : mat) (x : vec) (cs : list Qc) : Prop :=
  monic_annih n A x cs /\
  (forall cs', monic_annih n A x cs' -> (length cs <= length cs')%nat) /\
  (forall cs', monic_annih n A x cs' -> length cs' = length cs -> cs' = cs).

(** ** Concrete matrices from integer tables *)
Definition mkmat (l : list (list Z)) : mat := fun i j => qz (nth j (nth i l []) 0%Z).
Definition mkvec (l : list Z) : vec := fun i => qz (nth i l 0%Z).
Definition vlist (n : nat) (v : vec) : list Qc := map v (seq 0 n).
Definition mlist (n : nat) (A : mat) : list (list Qc) := map (fun i => vlist n (A i)) (seq 0 n).

Definition symb (n : nat) (A : mat) : bool :=
  forallb (fun i => forallb (fun j => Qceqb (A i j) (A j i)) (seq 0 n)) (seq 0 n).

Lemma symb_true : forall n A, symb n A = true -> symmetric n A.
Proof.
  unfold symb, symmetric. intros n A H i j Hi Hj.
  rewrite forallb_forall in H.
  specialize (H i (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Hi))).
  rewrite forallb_forall in H.
  apply Qceqb_true, H, in_seq. lia.
Qed.

Lemma nth_map_seq : forall (B : Type) (f : nat -> B) n i d, (i < n)%nat ->
  nth i (map f (seq 0 n)) d = f i.
Proof.
  intros B f n i d Hi.
  rewrite nth_indep with (d' := f 0%nat) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Lemma vlist_veq : forall n u v, vlist n u = vlist n v -> veq n u v.
Proof.
  unfold vlist, veq. intros n u v H i Hi.
  rewrite <- (nth_map_seq _ u n i 0 Hi), <- (nth_map_seq _ v n i 0 Hi), H.
  reflexivity.
Qed.

Lemma mlist_meq : forall n A B, mlist n A = mlist n B -> meq n A B.
Proof.
  unfold mlist, meq. intros n A B H i j Hi Hj.
  assert (E : vlist n (A i) = vlist n (B i)).
  { rewrite <- (nth_map_seq _ (fun r => vlist n (A r)) n i [] Hi),
            <- (nth_map_seq _ (fun r => vlist n (B r)) n i [] Hi), H.
    reflexivity. }
  apply (vlist_veq n _ _ E j Hj).
Qed.

(** ** Polynomials as coefficient lists (constant term first) *)
Fixpoint padd (p q : list Qc) : list Qc :=
  match p, q with
  | [], _ => q
  | _, [] => p
  | a :: p', b :: q' => (a + b) :: padd p' q'
  end.
Fixpoint pmul (p q : list Qc) : list Qc :=
  match p with
  | [] => []
  | a :: p' => padd (map (fun b => a * b) q) (0 :: pmul p' q)
  end.

(** ** Determinant (Laplace expansion along row 0) and the (n, T) decoder *)
Definition minor (M : mat) (j : nat) : mat :=
  fun r k => M (S r) (if Nat.ltb k j then k else S k).
Definition sgn (j : nat) : Qc := if Nat.even j then 1 else - (1).
Fixpoint det (n : nat) (M : mat) : Qc :=
  match n with
  | O => 1
  | S n' => sumf (S n') (fun j => sgn j * M O j * det n' (minor M j))
  end.

Section Decoder.
  (** The decoder sees only the dimension [n] and the record [T]. *)
  Variable n : nat.
  Variable T : list Qc.
  Definition tm (k : nat) : Qc := nth k T 0.
  Definition hankel (sh : nat) : mat := fun i j => tm (i + j + sh).
  Fixpoint dfind (fuel r : nat) : nat :=
    match fuel with
    | O => r
    | S f => if Qceqb (det (S r) (hankel 0)) 0 then r else dfind f (S r)
    end.
  (** [d]: the last [r] for which the leading Hankel minors of sizes 1..r are nonzero. *)
  Definition dec_d : nat := dfind n 0.
  Definition replcol (M : mat) (i : nat) (b : vec) : mat :=
    fun r k => if Nat.eqb k i then b r else M r k.
  (** Cramer solve of [G c = -(m_d, ..., m_{2d-1})]. *)
  Definition dec_c (i : nat) : Qc :=
    let d := dec_d in
    det d (replcol (hankel 0) i (fun r => - tm (d + r))) / det d (hankel 0).
  (** Monic polynomial [p], constant term first. *)
  Definition dec_p : list Qc := map dec_c (seq 0 dec_d) ++ [1].
  (** Companion matrix: [C e_j = e_{j+1}] for [j < d-1], [C e_{d-1} = -c]. *)
  Definition dec_C : mat := fun r k =>
    if Nat.ltb (S k) dec_d then (if Nat.eqb r (S k) then 1 else 0) else - dec_c r.
  Definition dec_G : mat := hankel 0.
End Decoder.
