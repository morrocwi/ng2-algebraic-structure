<!-- SPDX-FileCopyrightText: 2026 Yaoharee Lahtee -->
<!-- SPDX-License-Identifier: MIT -->
# NG2 Coq status

Toolchain: The Coq Proof Assistant 8.20.1, stdlib only (QArith, Qcanon, ZArith, Lists). No MathComp.
Build: `make all` in `coq/` (compile, Print Assumptions gate, `coqchk -o -silent -Q . NG2`).
Result: 80/80 `Print Assumptions` blocks read `Closed under the global context`; coqchk exit 0, `Axioms: <none>`, no unsafe fixpoints, no assumed positivity, no type-in-type.

Representation: numbers are `Qc` (normalised rationals, so `=`/`<>` are exact rational (in)equality); `no_rational_sqrt2` is also stated on raw `Q` with Qeq-negation. A vector is `nat -> Qc` read on indices `< n`; a matrix is `nat -> nat -> Qc`; polynomials are coefficient lists, constant term first. All sums are finite (`sumf n`). No reals, limits or continuum.

## Claim map

| Paper claim (carrier) | Status | Theorems |
|---|---|---|
| tex 43 `T=(v_j^Tv_j, v_j^TAv_j)_{j=0}^{n-1}=(m_0,...,m_{2n-1})` (thm:recon R0) | Coq-checked (general: all n, all symmetric A, all x) | `NG2Reader.acquire_moments`, `dot_mv_sym`, `dot_vpow` |
| tex 49 thm:recon R5: decoded d = 0 iff x = 0, and then decoded p = 1 | Coq-checked (general: all n>=1, all A, all x; the decoder sees only (n,T)) | `NG2Recon.recon_R5`, `recon_R5_nonzero`, `dot_self_zero`; instances `NG2Instances.inst_zero_R5`, `inst_P4_R5`, `inst_K3_R5`, `inst_n1_R5`, `inst_iso_R5` |
| tex 49 thm:recon R1 decoder correctness for general n, R2 p monic/annihilating/least/unique, R3 (AV=VC, Ve0=x, G=V^TV, G positive definite, C^TG=GC, independence, Krylov span), R4 isometric equivalence | NOT proved in general. Proof on paper only; finite diagnostic only (771 graphs, n=2..5, one beta,gamma). Coq-checked only at instances: the (n,T)-only decoder `dec_d/dec_p/dec_C/dec_G` returns the paper literals at P4, K3 (d=2<3), n=1, zero seed (d=0, p=1), isometry fixture; least/unique monic annihilator proved at the four n=2 fixtures | `NG2Root.root_decode_d`, `root_decode_p`, `NG2Instances.inst_P4_reader_computed`, `inst_zero_literals`, `inst_K3_literals`, `inst_n1_literals`, `inst_iso_literals`, `NG2Obstruct.order_polynomials`, `order_decoded`, `sym_polynomials` |
| tex 78-83 thm:reader: X_{-1}=0, X_0=x, recurrence, y_j=x^TX_j determine T; e_i readings | Coq-checked (general: all n, all A with no symmetry hypothesis for the inversion, all beta, all gamma<>0) | `NG2Reader.reader_inverts`, `reader_symmetric` (A=A^T gives `acquire`), `reader_initial_state`, `reader_step`, `dot_unit_l`, `reader_coordinate`, `f_diagonal` |
| tex 90 "The inversion itself does not require symmetry" | Coq-checked (general) + skew instance | `reader_inverts`, `NG2Instances.inst_skew_reader` |
| tex 95-99 prop:root, data tex 104-120 | Coq-checked (exact instance) | `NG2Root.root_L4_symmetric`, `root_record`, `root_gram_literal`, `root_det_G`, `root_gram_solve`, `root_decode_d`, `root_decode_p`, `root_factorization`, `root_w_nonzero`, `root_w_annihilated`, `root_w_Sw_independent`, `root_no_eigenvector`, `NG2Sqrt2.no_rational_sqrt2`, `no_Qc_sqrt2`, `root_SW_literal`, `root_sector_invariant`, `root_SW_square`, `root_field_injective`, `root_field_product`, `root_field_norm_nonzero`, `root_field_inverse`, `root_source_embedding`, `root_source_embedding_krylov` |
| tex 124 prop:order | Coq-checked (exact counterexample) | `NG2Obstruct.order_symmetric`, `order_records`, `order_cyclic`, `order_polynomials`, `order_decoded`, `order_sums`, `order_multiset`, `order_polys_differ`, `order_no_sum_decoder`, `order_no_multiset_decoder` |
| tex 144 prop:sym | Coq-checked (exact counterexample) | `NG2Obstruct.sym_A_symmetric`, `sym_J_not_symmetric`, `sym_records`, `sym_cyclic`, `sym_polynomials`, `sym_polys_differ`, `sym_A_square`, `sym_J_square`, `sym_J_moments`, `sym_no_decoder` |

Instances (C9 a/b): `NG2Instances.inst_*_R5` (R5 at zero seed, P4, K3, n=1, isometry fixture), `NG2Instances.inst_P4_R0`, `inst_P4_reader` (all beta, gamma<>0), `inst_P4_reader_computed` (beta,gamma) = (15/8,-1/8) and (0,3) by vm_compute, `inst_zero_*`, `inst_K3_*`, `inst_n1_*`, `inst_iso_*` (U^TU=I, B=UAU^T, same record and p as A).

## Not proved (honest scope)

- thm:recon R1-R4 for general n (the decoder's correctness, minimality/uniqueness of p, Gram positive definiteness, C^TG=GC, isometric equivalence). The paper proof stands as a proof on paper only; Coq covers R0 and R5 in general and the listed instances.
- prop:root: `w <> 0` is proved by computing w, not from minimality of p; independence of w, Sw is proved by a nonzero 2x2 minor and, separately, via the paper's route (`root_no_eigenvector`, uses `no_Qc_sqrt2`).
- Mutation tests (C9 c) are not part of this directory; they are run by the auditor in a throwaway copy.
