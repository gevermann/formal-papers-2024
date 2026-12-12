# Formalization of `arxiv:2412.17003`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** Anonymous Shamir's Secret Sharing via Reed-Solomon Codes Against Permutations, Insertions, and Deletions
- **Author:** Roni Con
- **Source:** <https://arxiv.org/abs/2412.17003v3>
- **License:** `CC-BY-4.0` (Lean 4 formalization licensed under Apache-2.0)

## Scope

This package formalizes the main coding-theoretic, cryptographic, and algebraic results of Con (2024):

- Equating `(n - t)`-robustness against permutations, insertions, and deletions (`SubseqRobust`) with unique secret reconstruction in anonymous Shamir's secret sharing (`clm_correcting_cond`, `cor_ano_sec_ramp`).
- The algebraic characterization of `(n - (2k - 1))`-robustness of Reed-Solomon codes `RS_{n,k}(α)` via the `(2k - 1) × (2k - 1)` matrix `V_{I,J}(α)` (`prop_algebraic_condition`).
- Combinatorial structure of minimal equal sub-pairs (`clm_no_intersection_eq_sub_pair`, `clm_two_dis_ind_in_free`) and the formal determinant non-vanishing theorem (`prop_formal_det_1`).
- Existence of robust Reed-Solomon codes over sufficiently large finite fields via the Schwartz-Zippel lemma (`sz_lemma`, `prop_existence_first_cond`, `prop_determinant_implies_robustness`, `thm_main`).
- The explicit `k = 2` construction over cubic field extensions of fields with `char ≠ 2` (`explicitAlphaK2`, `thm_cnst_k_2`).
- Unconditional non-vacuity witnesses (`NonVacuity.lean`).

## Main Results

| Source Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Claim 2.3 (`clm:correcting-cond`) | `Papers.arxiv_2412_17003.clm_correcting_cond` | `CodingAndAnonymity` |
| Corollary 1.2 / 2.4 (`cor:ano-sec-ramp`) | `Papers.arxiv_2412_17003.cor_ano_sec_ramp` | `CodingAndAnonymity` |
| Proposition 2.5 (`prop:algebraic-condition`) | `Papers.arxiv_2412_17003.prop_algebraic_condition` | `CodingAndAnonymity` |
| Claim 3.5 (`clm:no-intersection-eq-sub-pair`) | `Papers.arxiv_2412_17003.clm_no_intersection_eq_sub_pair` | `MinimalSubpairsAndDet` |
| Claim 3.9 (`clm:two-dis-ind-in-free`) | `Papers.arxiv_2412_17003.clm_two_dis_ind_in_free` | `MinimalSubpairsAndDet` |
| Proposition 3.10 (`prop:formal-det-1`) | `Papers.arxiv_2412_17003.prop_formal_det_1` | `MinimalSubpairsAndDet` |
| Lemma (`lem:sz-lemma`) | `Papers.arxiv_2412_17003.sz_lemma` | `SchwartzZippelAndExistence` |
| Proposition 3.11 (`prop:existance-first-cond`) | `Papers.arxiv_2412_17003.prop_existence_first_cond` | `SchwartzZippelAndExistence` |
| Proposition 4.1 (`prop:determinant-implies-robustness`) | `Papers.arxiv_2412_17003.prop_determinant_implies_robustness` | `RobustnessAndMain` |
| Theorem 1.1 / 4.2 (`thm:main`) | `Papers.arxiv_2412_17003.thm_main` | `RobustnessAndMain` |
| Theorem 5.2 (`thm:cnst-k-2`) | `Papers.arxiv_2412_17003.thm_cnst_k_2` | `ExplicitK2` |

## Formalization Notes

- `thm_main` proves existence of an evaluation vector `α : Fin n ↪ F` such that `RS_{n,k}(α)` is `(n - (2k - 1))`-robust against permutations, insertions, and deletions under the paper's field-size hypothesis `q ≥ 200 * (C(n, 2k - 1) * (2k)!)^2`.
- `thm_cnst_k_2` is stated over any field extension `E / F` with `2 ≠ (0 : F)` and `γ ∈ E` such that `1, γ, γ^2` are `F`-linearly independent, capturing `F_{q^3}` (or any degree-`≥ 3` extension) without fixing a concrete minimal polynomial.
- Section 5.2 (`thm:cnst-k-gen`, general `k ≥ 2` explicit construction via Sidon sets) is left out of scope in this package.
