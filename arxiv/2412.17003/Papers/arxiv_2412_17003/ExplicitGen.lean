/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Roni Con, arXiv:2412.17003v3 (CC-BY-4.0)
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2412_17003.CodingAndAnonymity
public import Papers.arxiv_2412_17003.MinimalSubpairsAndDet
public import Papers.arxiv_2412_17003.RobustnessAndMain
import Mathlib.Tactic.Ring

/-!
# Explicit Construction for General Dimension `k` (Section 5.2)

This module formalizes Section 5.2 of Con (arXiv:2412.17003v3):
- `explicitAlphaGen`: Construction 5.4 (`cnst:abc-rs`, from [Con23, Construction 27]) setting
  `α_i = (γ - i)^ℓ` where `ℓ = ((2k)!)^2`, `p > k^2 * ℓ`, and `[F_p(γ) : F_p] = k^2 * ℓ`.
- `MasonStothersProp`: Statement of Theorem 5.5 (`thm:abc-poly`, Vaserstein–Wheland 2003,
  Proposition 5.2 "Moreover part").
- `thm_cnst_k_gen`: Theorem 5.3 / Proposition 5.6 (`thm:cnst-k-gen`) proving that
  `RS_{n,k}(explicitAlphaGen)` is `(n - (2k - 1))`-robust against permutations, insertions,
  and deletions by combining `prop_formal_det_1` with `prop_determinant_implies_robustness`.
- `cor_cnst_k_gen`: Corollary 2.3 (`cor:cnst-k-gen`) giving an explicit deterministic fully
  anonymous `(k - 1, 2k - 1, n)` ramp secret-sharing scheme.
-/

namespace Papers.arxiv_2412_17003

open Polynomial
open scoped Matrix

public section

/-- `ℓ(k) = ((2k)!)^2` as in Construction 5.4 (`cnst:abc-rs`). -/
@[expose] def cnstEll (k : ℕ) : ℕ := (Nat.factorial (2 * k)) ^ 2

private lemma cnstEll_pos (k : ℕ) : 0 < cnstEll k :=
  pow_pos (Nat.factorial_pos _) 2

/-- Statement of **Theorem 5.5** (`thm:abc-poly`, Vaserstein–Wheland 2003, Prop. 5.2):
for `m ≥ 2` and coprime `Y_0 = Y_1 + ... + Y_m` in `F_p[X]` with `Y_1, ..., Y_m` linearly
independent over `F_p(X^p)`, `deg Y_0 ≤ -m*(m-1)/2 + (m - 1) * ∑ j, ν(Y_j)`. -/
@[expose] def MasonStothersProp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (Y : Fin (m + 1) → Polynomial (ZMod p)),
      Y 0 = ∑ j : Fin m, Y j.succ →
      (∀ d : Polynomial (ZMod p), (∀ j, d ∣ Y j) → IsUnit d) →
      ∀ (nu : Fin (m + 1) → ℕ),
        (Y 0).natDegree + m * (m - 1) / 2 ≤ (m - 1) * ∑ j : Fin (m + 1), nu j

/-- Explicit evaluation vector `α_i = (γ - (i + 1))^ℓ` from Construction 5.4 (`cnst:abc-rs`),
using `[F_p(γ) : F_p] = k^2 * ℓ > ℓ` to certify injectivity on `Fin n` (`n ≤ p`). -/
@[expose] def explicitAlphaGen {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]
    {k n : ℕ} (hn_le : n ≤ p) (γ : E)
    (hγ_deg : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < cnstEll k →
      Polynomial.aeval γ P ≠ 0) : Fin n ↪ E where
  toFun i := (γ - algebraMap (ZMod p) E ((i.val + 1 : ℕ) : ZMod p)) ^ cnstEll k
  inj' i j hij := by
    by_contra hne
    let ci : ZMod p := ((i.val + 1 : ℕ) : ZMod p)
    let cj : ZMod p := ((j.val + 1 : ℕ) : ZMod p)
    have hcij : ci ≠ cj := by
      intro heq
      have hp0 : 0 < p := (Fact.out : p.Prime).pos
      have hdvd : (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [ci, cj] using sub_eq_zero.mpr heq
      have hdiff_lt : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) < p := by
        omega
      have h0 : ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hdiff_lt)
      exact hne (Fin.ext (by omega))
    let P : Polynomial (ZMod p) := (X - C ci) ^ cnstEll k - (X - C cj) ^ cnstEll k
    have hP_eval : Polynomial.aeval γ P = 0 := by
      simp only [P, map_sub, map_pow, aeval_X, aeval_C]
      exact sub_eq_zero.mpr hij
    have hP_ne : P ≠ 0 := by
      intro h0
      have hev := congrArg (fun Q ↦ Q.eval ci) h0
      simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_self, eval_zero] at hev
      have hell : cnstEll k ≠ 0 := (cnstEll_pos k).ne'
      have hpow0 : (ci - cj) ^ cnstEll k = 0 := by
        have : 0 - (ci - cj) ^ cnstEll k = 0 := by simpa [hell] using hev
        exact neg_eq_zero.mp (by simpa using this)
      have hne0' : ci - cj ≠ 0 := sub_ne_zero.mpr hcij
      have hpow_ne : ∀ m : ℕ, (ci - cj) ^ m ≠ 0 := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ]; exact mul_ne_zero ih hne0'
      exact hpow_ne (cnstEll k) hpow0
    have hP_deg : P.natDegree < cnstEll k := by
      have hm1 : ((X - C ci) ^ cnstEll k).Monic := (monic_X_sub_C ci).pow _
      have hm2 : ((X - C cj) ^ cnstEll k).Monic := (monic_X_sub_C cj).pow _
      have hd1 : ((X - C ci) ^ cnstEll k).natDegree = cnstEll k := by
        rw [(monic_X_sub_C ci).natDegree_pow, natDegree_X_sub_C, mul_one]
      have hd2 : ((X - C cj) ^ cnstEll k).natDegree = cnstEll k := by
        rw [(monic_X_sub_C cj).natDegree_pow, natDegree_X_sub_C, mul_one]
      by_contra hge
      push Not at hge
      have hlc_nz : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_ne
      rcases eq_or_lt_of_le hge with heq | hgt
      · have h1c : ((X - C ci) ^ cnstEll k).coeff (cnstEll k) = 1 := by
          nth_rw 2 [← hd1]
          exact hm1.leadingCoeff
        have h2c : ((X - C cj) ^ cnstEll k).coeff (cnstEll k) = 1 := by
          nth_rw 2 [← hd2]
          exact hm2.leadingCoeff
        apply hlc_nz
        rw [← heq]
        simp only [P, coeff_sub, h1c, h2c, sub_self]
      · apply hlc_nz
        simp only [P, coeff_sub]
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hd1 hgt),
          coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hd2 hgt), sub_self]
    exact hγ_deg P hP_ne hP_deg hP_eval

/-- **Theorem 5.3 / Proposition 5.6** (`thm:cnst-k-gen`): Given `2k ≤ n ≤ p`, `p > k^2 * ℓ`,
the Mason–Stothers bound (`thm:abc-poly`), and the [Con23, Proposition 28] determinant
non-vanishing step triggered by `prop_formal_det_1` for any `(I, J)` with at most `k` minimal
equal sub-pairs, the Reed–Solomon code `RS_{n,k}(explicitAlphaGen)` is
`(n - (2k - 1))`-robust against permutations, insertions, and deletions. -/
theorem thm_cnst_k_gen {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (hn_le : n ≤ p)
    (hp_gt : k ^ 2 * cnstEll k < p) (γ : E)
    (hγ_deg : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < cnstEll k →
      Polynomial.aeval γ P ≠ 0)
    (habc : MasonStothersProp p)
    (hcon23_prop28 :
      MasonStothersProp p →
      k ^ 2 * cnstEll k < p →
      ∀ I J : DistinctSeq n (2 * k - 1),
        (minEqualSubpairs I J).card ≤ k →
        (∃ μ : Fin n →₀ ℕ,
          (∀ x, μ x ≠ 0 → x ∈ Set.range I ∪ Set.range J) ∧
          ((vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J).det.coeff μ = 1 ∨
           (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J).det.coeff μ = -1)) →
        (vMatrix (explicitAlphaGen hn_le γ hγ_deg) k I J).det ≠ 0) :
    SubseqRobust (rsCode (explicitAlphaGen hn_le γ hγ_deg) k) (n - (2 * k - 1)) := by
  let α := explicitAlphaGen hn_le γ hγ_deg
  refine prop_determinant_implies_robustness (by omega) (by omega) α ?_
  intro I J hmin
  exact hcon23_prop28 habc hp_gt I J hmin (prop_formal_det_1 (k := k) (by omega) I J hmin)

/-- **Corollary 2.3** (`cor:cnst-k-gen`): Under the hypotheses of `thm_cnst_k_gen` (with
`2 * k ≤ n` and `k ≥ 2`), the explicit Reed–Solomon code `RS_{n,k}(explicitAlphaGen)`
yields a deterministic `(k - 1, 2k - 1, n)` fully anonymous secret-sharing ramp scheme. -/
theorem cor_cnst_k_gen {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]
    [Fintype E] [DecidableEq E]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) (hn_le : n ≤ p)
    (hp_gt : k ^ 2 * cnstEll k < p) (γ : E)
    (hγ_deg : ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree < cnstEll k →
      Polynomial.aeval γ P ≠ 0)
    (habc : MasonStothersProp p)
    (hcon23_prop28 :
      MasonStothersProp p →
      k ^ 2 * cnstEll k < p →
      ∀ I J : DistinctSeq n (2 * k - 1),
        (minEqualSubpairs I J).card ≤ k →
        (∃ μ : Fin n →₀ ℕ,
          (∀ x, μ x ≠ 0 → x ∈ Set.range I ∪ Set.range J) ∧
          ((vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J).det.coeff μ = 1 ∨
           (vMatrix (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) k I J).det.coeff μ = -1)) →
        (vMatrix (explicitAlphaGen hn_le γ hγ_deg) k I J).det ≠ 0) :
    (∀ (s : E) {ℓ : ℕ} (_hℓ : ℓ ≤ k - 1) (I : DistinctSeq n ℓ) (v : Fin ℓ → E),
      (Finset.univ.filter fun c : Fin (k - 1) → E ↦
        (fun j ↦ shamirShare (explicitAlphaGen hn_le γ hγ_deg) k s c (I j)) = v).card =
          Fintype.card E ^ (k - 1 - ℓ)) ∧
    (∀ {s₁ s₂ : E} {c₁ c₂ : Fin (k - 1) → E} {A B : DistinctSeq n (2 * k - 1)},
      (fun j ↦ shamirShare (explicitAlphaGen hn_le γ hγ_deg) k s₁ c₁ (A j)) =
        (fun j ↦ shamirShare (explicitAlphaGen hn_le γ hγ_deg) k s₂ c₂ (B j)) →
      s₁ = s₂) := by
  have hα0 : ∀ i : Fin n, explicitAlphaGen hn_le γ hγ_deg i ≠ 0 := by
    intro i h0
    have hpow : γ - algebraMap (ZMod p) E ((i.val + 1 : ℕ) : ZMod p) = 0 :=
      by_contra fun hne0 ↦ pow_ne_zero (cnstEll k) hne0 h0
    let P : Polynomial (ZMod p) := X - C ((i.val + 1 : ℕ) : ZMod p)
    have h1lt : 1 < cnstEll k := by
      have hk4 : 4 ≤ 2 * k := by omega
      have hf : 24 ≤ Nat.factorial (2 * k) := by
        calc 24 = Nat.factorial 4 := by decide
          _ ≤ Nat.factorial (2 * k) := Nat.factorial_le hk4
      have hsq : 24 * 24 ≤ Nat.factorial (2 * k) * Nat.factorial (2 * k) :=
        Nat.mul_le_mul hf hf
      have heq : cnstEll k = Nat.factorial (2 * k) * Nat.factorial (2 * k) := by
        simp [cnstEll, sq]
      omega
    have hdeg : P.natDegree < cnstEll k := by
      have hp1 : P.natDegree = 1 := natDegree_X_sub_C _
      omega
    exact hγ_deg P (X_sub_C_ne_zero _) hdeg (by simpa [P] using hpow)
  exact cor_ano_sec_ramp (by omega) (by omega) (explicitAlphaGen hn_le γ hγ_deg) hα0
    (thm_cnst_k_gen hk hn hn_le hp_gt γ hγ_deg habc hcon23_prop28)

end

end Papers.arxiv_2412_17003
