/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Roni Con, arXiv:2412.17003v3 (CC-BY-4.0)
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2412_17003.CodingAndAnonymity
public import Papers.arxiv_2412_17003.MinimalSubpairsAndDet
public import Papers.arxiv_2412_17003.RobustnessAndMain

/-!
# Explicit Construction for `k = 2` (Theorem 5.2)

This module formalizes Construction 5.1 (`const:explicit-n-2`) and Theorem 5.2 (`thm:cnst-k-2`)
of Con (arXiv:2412.17003v3): over a field extension `E / F` where `char F ≠ 2` and `1, γ, γ^2`
are `F`-linearly independent, setting `α_i = δ_i + δ_i^2 γ` for distinct `δ_i ∈ F` yields an
explicit Reed-Solomon code `RS_{n,2}(α)` that is `(n - 3)`-robust against permutations,
insertions, and deletions.
-/

namespace Papers.arxiv_2412_17003

public section

/-- Explicit evaluation vector `α_i = δ_i + δ_i^2 * γ` from Construction 5.1
(`const:explicit-n-2`). -/
@[expose] def explicitAlphaK2 {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (δ : Fin n ↪ F) (γ : E)
    (hγ : ∀ a b c : F,
      algebraMap F E a + algebraMap F E b * γ + algebraMap F E c * γ ^ 2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0) : Fin n ↪ E where
  toFun i := algebraMap F E (δ i) + algebraMap F E (δ i ^ 2) * γ
  inj' i j hij := by
    have h0 : algebraMap F E (δ i - δ j) + algebraMap F E (δ i ^ 2 - δ j ^ 2) * γ +
        algebraMap F E 0 * γ ^ 2 = 0 := by
      simp only [map_sub, map_zero, zero_mul, add_zero]
      have hsub : algebraMap F E (δ i) + algebraMap F E (δ i ^ 2) * γ -
          (algebraMap F E (δ j) + algebraMap F E (δ j ^ 2) * γ) = 0 := sub_eq_zero.mpr hij
      calc algebraMap F E (δ i) - algebraMap F E (δ j) +
            (algebraMap F E (δ i ^ 2) - algebraMap F E (δ j ^ 2)) * γ
          = algebraMap F E (δ i) + algebraMap F E (δ i ^ 2) * γ -
              (algebraMap F E (δ j) + algebraMap F E (δ j ^ 2) * γ) := by ring
        _ = 0 := hsub
    have hlin := (hγ (δ i - δ j) (δ i ^ 2 - δ j ^ 2) 0 h0).1
    exact δ.injective (sub_eq_zero.mp hlin)

/-- **Theorem 5.2** (`thm:cnst-k-2`): Let `F` be a field with `2 ≠ (0 : F)`, `E` an extension
field of `F`, and `γ ∈ E` such that `1, γ, γ^2` are `F`-linearly independent. For any `n ≥ 3`
distinct elements `δ : Fin n ↪ F`, the explicit Reed-Solomon code `RS_{n,2}(α)` with
`α_i = δ_i + δ_i^2 γ` is `(n - 3)`-robust against permutations, insertions, and deletions. -/
theorem thm_cnst_k_2 {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hchar : (2 : F) ≠ 0) {n : ℕ} (hn : 3 ≤ n) (δ : Fin n ↪ F) (γ : E)
    (hγ : ∀ a b c : F,
      algebraMap F E a + algebraMap F E b * γ + algebraMap F E c * γ ^ 2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0) :
    SubseqRobust (rsCode (explicitAlphaK2 δ γ hγ) 2) (n - 3) := by
  let α := explicitAlphaK2 δ γ hγ
  change SubseqRobust (rsCode α 2) (n - (2 * 2 - 1))
  refine prop_determinant_implies_robustness (k := 2) (by omega) (by omega) α ?_
  intro I J hmin hdet
  let a0 : F := δ (I 0)
  let a1 : F := δ (I 1)
  let a2 : F := δ (I 2)
  let b0 : F := δ (J 0)
  let b1 : F := δ (J 1)
  let b2 : F := δ (J 2)
  have ha01 : a0 ≠ a1 := fun h ↦ absurd (I.injective (δ.injective h)) (by decide)
  have ha02 : a0 ≠ a2 := fun h ↦ absurd (I.injective (δ.injective h)) (by decide)
  have ha12 : a1 ≠ a2 := fun h ↦ absurd (I.injective (δ.injective h)) (by decide)
  have hb01 : b0 ≠ b1 := fun h ↦ absurd (J.injective (δ.injective h)) (by decide)
  let p0 : F := a1 * b2 - a2 * b1 - (a0 * b2 - a2 * b0) + (a0 * b1 - a1 * b0)
  let p1 : F := (a1 * b2 ^ 2 - a2 * b1 ^ 2 - (a0 * b2 ^ 2 - a2 * b0 ^ 2) +
      (a0 * b1 ^ 2 - a1 * b0 ^ 2)) +
    (a1 ^ 2 * b2 - a2 ^ 2 * b1 - (a0 ^ 2 * b2 - a2 ^ 2 * b0) +
      (a0 ^ 2 * b1 - a1 ^ 2 * b0))
  let p2 : F := a1 ^ 2 * b2 ^ 2 - a2 ^ 2 * b1 ^ 2 - (a0 ^ 2 * b2 ^ 2 - a2 ^ 2 * b0 ^ 2) +
    (a0 ^ 2 * b1 ^ 2 - a1 ^ 2 * b0 ^ 2)
  have hdet_decomp : (vMatrix α 2 I J).det =
      algebraMap F E p0 + algebraMap F E p1 * γ + algebraMap F E p2 * γ ^ 2 := by
    rw [Matrix.det_fin_three]
    have hcol0 : ∀ r : Fin 3, vMatrix α 2 I J r 0 = 1 := fun r ↦ by simp [vMatrix]
    have hcol1 : ∀ r : Fin 3, vMatrix α 2 I J r 1 =
        algebraMap F E (δ (I r)) + algebraMap F E (δ (I r) ^ 2) * γ := fun r ↦ by
      simp [vMatrix, α, explicitAlphaK2]
    have hcol2 : ∀ r : Fin 3, vMatrix α 2 I J r 2 =
        algebraMap F E (δ (J r)) + algebraMap F E (δ (J r) ^ 2) * γ := fun r ↦ by
      simp [vMatrix, α, explicitAlphaK2]
    rw [hcol0 0, hcol0 1, hcol0 2, hcol1 0, hcol1 1, hcol1 2, hcol2 0, hcol2 1, hcol2 2]
    simp only [p0, p1, p2, a0, a1, a2, b0, b1, b2, map_add, map_sub, map_mul, map_pow]
    ring
  rw [hdet_decomp] at hdet
  obtain ⟨hp0, hp1, hp2⟩ := hγ p0 p1 p2 hdet
  have ha10_ne : a1 - a0 ≠ 0 := sub_ne_zero.mpr ha01.symm
  let u : F := (b1 - b0) / (a1 - a0)
  let v : F := b0 - u * a0
  have hb0_eq : b0 = u * a0 + v := by simp only [v]; ring
  have hb1_eq : b1 = u * a1 + v := by
    simp only [u, v]
    field_simp [ha10_ne]
    ring
  have hb2_eq : b2 = u * a2 + v := by
    have hp0' : (b1 - b0) * (a2 - a0) = (b2 - b0) * (a1 - a0) := by
      rw [← sub_eq_zero]
      dsimp only [p0] at hp0
      calc (b1 - b0) * (a2 - a0) - (b2 - b0) * (a1 - a0)
          = -(a1 * b2 - a2 * b1 - (a0 * b2 - a2 * b0) + (a0 * b1 - a1 * b0)) := by ring
        _ = 0 := by rw [hp0, neg_zero]
    have hmul_eq : b2 * (a1 - a0) = (u * a2 + v) * (a1 - a0) := by
      simp only [u, v]
      field_simp [ha10_ne]
      calc b2 * (a1 - a0) = (b2 - b0) * (a1 - a0) + b0 * (a1 - a0) := by ring
        _ = (b1 - b0) * (a2 - a0) + b0 * (a1 - a0) := by rw [hp0']
        _ = (b1 - b0) * a2 + ((a1 - a0) * b0 - a0 * (b1 - b0)) := by ring
    exact mul_right_cancel₀ ha10_ne hmul_eq
  have hu_ne : u ≠ 0 := by
    simp only [u]
    exact div_ne_zero (sub_ne_zero.mpr hb01.symm) ha10_ne
  have hvand_ne : (a1 - a0) * (a2 - a0) * (a2 - a1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha10_ne (sub_ne_zero.mpr ha02.symm)) (sub_ne_zero.mpr ha12.symm)
  have hv_eq : v = 0 := by
    have hp2_fac : p2 = -2 * u * v * ((a1 - a0) * (a2 - a0) * (a2 - a1)) := by
      dsimp only [p2]
      rw [hb0_eq, hb1_eq, hb2_eq]
      ring
    rw [hp2_fac] at hp2
    have hmul0 : -2 * u * v = 0 := (mul_eq_zero.mp hp2).resolve_right hvand_ne
    have h2u_ne : -2 * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hchar) hu_ne
    exact (mul_eq_zero.mp hmul0).resolve_left h2u_ne
  have hu_eq : u = 1 := by
    have hp1_fac : p1 = (u ^ 2 - u) * ((a1 - a0) * (a2 - a0) * (a2 - a1)) := by
      dsimp only [p1]
      rw [hb0_eq, hb1_eq, hb2_eq, hv_eq]
      ring
    rw [hp1_fac] at hp1
    have hmul0 : u ^ 2 - u = 0 := (mul_eq_zero.mp hp1).resolve_right hvand_ne
    have hfac : u * (u - 1) = 0 := by rw [← hmul0]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hu_ne)
  have hIJ : I = J := by
    ext r
    have hr : δ (I r) = δ (J r) := by
      fin_cases r
      · change a0 = b0; rw [hb0_eq, hu_eq, hv_eq]; ring
      · change a1 = b1; rw [hb1_eq, hu_eq, hv_eq]; ring
      · change a2 = b2; rw [hb2_eq, hu_eq, hv_eq]; ring
    exact congrArg Fin.val (δ.injective hr)
  have hsingle : ∀ r : Fin 3, ({r} : Finset (Fin 3)) ∈ minEqualSubpairs I J := by
    intro r
    simp only [minEqualSubpairs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨⟨r, Finset.mem_singleton_self r⟩, by simp [hIJ]⟩, fun U hU hU_eq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hU_eq.1
    have hx_eq : x = r := Finset.mem_singleton.mp (hU.subset hx)
    apply hU.ne
    ext y
    exact ⟨fun hy ↦ hU.subset hy, fun hy ↦ by rw [Finset.mem_singleton.mp hy, ← hx_eq]; exact hx⟩
  have hsub : ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))) ⊆
      minEqualSubpairs I J := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hsingle 0
    · rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hsingle 1
      · rw [Finset.mem_singleton.mp hS]
        exact hsingle 2
  have hcard3 : ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))).card = 3 := by
    decide
  have h3le : 3 ≤ (minEqualSubpairs I J).card := by
    simpa [hcard3] using Finset.card_le_card hsub
  omega

end

end Papers.arxiv_2412_17003
