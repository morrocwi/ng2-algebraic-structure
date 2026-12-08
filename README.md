# Algebraic Structure from Finite Scalar Histories

Exact Reconstruction and Information-Loss Obstructions over the Rationals (NG2).

## Abstract

Given a known dimension n, the pointed cyclic restriction of a symmetric rational matrix is reconstructed from 2n ordered scalar records: its minimal polynomial and, for a nonzero seed, its operator and positive-definite Gram form. The same data follow from a single-coordinate history of a second-order recurrence. For the four-vertex path, eight integer records give an exact two-dimensional representation of Q(sqrt 2). Fixed-seed counterexamples show that the sum and the unordered multiset of records are insufficient, and that dropping symmetry invalidates the quadratic acquisition protocol. Paper: `paper/ng2.pdf`.

## Formal verification

Machine-checked with Coq 8.20.1 (standard library only, no MathComp). `make -C coq` compiles the development, runs `Print Assumptions` on every theorem (each block must read `Closed under the global context`), and runs `coqchk -o -silent` (no axioms, no bypassed checks). Details and the full theorem list: `coq/STATUS.md`.

Representation choices: numbers are `Qc` (normalised rationals, so `=` and `<>` are exact rational equality and inequality; `no_rational_sqrt2` is also stated on raw `Q` with Qeq-negation); a vector is `nat -> Qc` read on indices below n; a matrix is `nat -> nat -> Qc`; polynomials are coefficient lists, constant term first. All sums are finite. No reals, limits or continuum.

## Claim status

"Coq-checked (general)" means proved for all n and, for the reader, all beta and all gamma not equal to 0. Names below are in `coq/*.v`.

| Claim | Status | Coq theorems |
|---|---|---|
| thm:recon R0 (acquired pairs equal the moments m_0..m_{2n-1}, A symmetric) | Coq-checked (general) | `NG2Reader.acquire_moments`, `dot_mv_sym`, `dot_vpow` |
| thm:recon R5 (decoded d = 0 iff x = 0, and then p = 1) | Coq-checked (general: all n >= 1, all A) | `NG2Recon.recon_R5`, `NG2Recon.recon_R5_nonzero`, `NG2Recon.dot_self_zero`; instances `NG2Instances.inst_zero_R5`, `NG2Instances.inst_P4_R5`, `NG2Instances.inst_K3_R5`, `NG2Instances.inst_n1_R5`, `NG2Instances.inst_iso_R5` |
| thm:recon R1-R4 (decoder from (n,T) only; p monic, annihilating, least, unique; Gram, intertwining, independence; isometric equivalence) | proof on paper only for general n; finite diagnostic only (771 graphs, n=2..5, one beta,gamma). Coq checks only: decoded d and p literals at P4, zero seed, K3, n=1 and the isometry fixture (plus Gram literal and det G = 1 at P4); least and unique p at the four n=2 fixtures. G positive definite, C^TG=GC, intertwining and isometric equivalence: not Coq-checked | `NG2Root.root_decode_d`, `NG2Root.root_decode_p`, `NG2Instances.inst_P4_reader_computed`, `NG2Instances.inst_zero_literals`, `NG2Instances.inst_K3_literals`, `NG2Instances.inst_n1_literals`, `NG2Instances.inst_iso_literals`, `NG2Obstruct.order_polynomials`, `NG2Obstruct.order_decoded`, `NG2Obstruct.sym_polynomials` |
| thm:reader (inversion of the recurrence; e_i readings) | Coq-checked (general; no symmetry hypothesis for the inversion) | `NG2Reader.reader_inverts`, `reader_symmetric`, `reader_initial_state`, `reader_step`, `dot_unit_l`, `reader_coordinate`, `f_diagonal`; skew instance `NG2Instances.inst_skew_reader` |
| prop:root (field sector, P4 path) | Coq-checked (exact instance) | `NG2Root.root_record`, `root_gram_literal`, `root_det_G`, `root_decode_p`, `root_factorization`, `root_w_nonzero`, `root_w_annihilated`, `root_w_Sw_independent`, `root_no_eigenvector`, `root_SW_square`, `root_field_injective`, `root_field_product`, `root_field_inverse`, `root_source_embedding`; `NG2Sqrt2.no_rational_sqrt2`, `no_Qc_sqrt2` |
| prop:order (sum and multiset insufficient) | Coq-checked (exact counterexample) | `NG2Obstruct.order_symmetric`, `order_records`, `order_cyclic`, `order_polynomials`, `order_sums`, `order_multiset`, `order_polys_differ`, `order_no_sum_decoder`, `order_no_multiset_decoder` |
| prop:sym (skew spoof) | Coq-checked (exact counterexample) | `NG2Obstruct.sym_A_symmetric`, `sym_J_not_symmetric`, `sym_records`, `sym_cyclic`, `sym_polynomials`, `sym_polys_differ`, `sym_J_moments`, `sym_no_decoder` |
| 771 graphs, n=2..5, Python check | finite diagnostic only (771 graphs, n=2..5, one beta,gamma) | `check/ng2_check.py` |

## Reproduce

    make all

Requirements: Coq 8.20.1, Python >= 3.10 (standard library only), pdflatex with standard TeX Live packages, pdftotext, GNU make. `make check` runs `python3 -I` and `python3 -I -O` on `check/ng2_check.py` and compares each output with `check/results.json`; `make manifest` regenerates `MANIFEST.sha256`.

Files beyond the core set: `coq/Makefile` (build, assumptions gate, coqchk gate), `coq/STATUS.md` (claim map and honest scope), `coq/Assumptions.v` (the `Print Assumptions` gate).

## Citation

See `CITATION.cff` (version 1.0.0, 2026-12-09). DOI: to be assigned. Cites the earlier release: rma: Retained Matrix Algebra, v1.0.1, doi:10.5281/zenodo.24980677.

## Licence

Paper (`paper/ng2.tex`, `paper/ng2.pdf`): CC-BY-4.0. Code, Coq sources, Makefile, CI, data and metadata: MIT. Copyright 2026 Yaoharee Lahtee. See `REUSE.toml` and `LICENSES/`.
