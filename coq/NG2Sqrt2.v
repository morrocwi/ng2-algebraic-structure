(* SPDX-FileCopyrightText: 2026 Yaoharee Lahtee *)
(* SPDX-License-Identifier: MIT *)
(** * No rational square root of 2 (tex 114: "For a reduced fraction r=a/b this
    forces both a and b even, a contradiction"). Finite parity argument. *)

From Coq Require Import QArith Qcanon ZArith Lia.
From NG2 Require Import NG2Base.

(** Integer core: [a^2 = 2 b^2] with [gcd a b = 1] is impossible. *)
Lemma no_coprime_sqrt2 : forall a b : Z,
  Z.gcd a b = 1%Z -> (a * a = 2 * (b * b))%Z -> False.
Proof.
  intros a b Hg Hab.
  assert (Ea : Z.even a = true).
  { destruct (Z.even a) eqn:E; auto.
    assert (Z.even (a * a) = Z.even (2 * (b * b))) by (rewrite Hab; reflexivity).
    rewrite Z.even_mul, E, Z.even_mul in H. simpl in H. discriminate. }
  apply Z.even_spec in Ea. destruct Ea as [k Hk]. subst a.
  assert (Hb : (b * b = 2 * (k * k))%Z) by lia.
  assert (Eb : Z.even b = true).
  { destruct (Z.even b) eqn:E; auto.
    assert (Z.even (b * b) = Z.even (2 * (k * k))) by (rewrite Hb; reflexivity).
    rewrite Z.even_mul, E, Z.even_mul in H. simpl in H. discriminate. }
  apply Z.even_spec in Eb. destruct Eb as [l Hl]. subst b.
  assert (D : (2 | Z.gcd (2 * k) (2 * l))%Z).
  { apply Z.gcd_greatest; [exists k | exists l]; lia. }
  rewrite Hg in D. apply Z.divide_1_r in D. lia.
Qed.

(** For all r : Q, not (r * r == 2): stated with Qeq-negation on raw Q (C10). *)
Theorem no_rational_sqrt2 : forall r : Q, ~ (r * r == 2)%Q.
Proof.
  intros r H.
  set (s := Qred r).
  assert (Hs : (s * s == 2)%Q).
  { unfold s. rewrite (Qred_correct r). exact H. }
  assert (Hg : Z.gcd (Qnum s) (QDen s) = 1%Z).
  { apply Qred_identity2. unfold s. apply Qred_involutive. }
  destruct s as [a b]. simpl in Hg.
  unfold Qeq in Hs. simpl in Hs.
  apply (no_coprime_sqrt2 a (Z.pos b) Hg). lia.
Qed.

(** The same statement on the normalised type [Qc]. *)
Theorem no_Qc_sqrt2 : forall r : Qc, r * r <> qz 2.
Proof.
  intros r H. apply (no_rational_sqrt2 (this r)).
  assert (E : Qred (this r * this r) = Qred (inject_Z 2)) by exact (f_equal this H).
  rewrite <- (Qred_correct (this r * this r)).
  rewrite E. apply Qred_correct.
Qed.
