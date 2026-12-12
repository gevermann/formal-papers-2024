/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Roni Con, arXiv:2412.17003v3 (CC-BY-4.0)
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2412_17003.CodingAndAnonymity
public import Papers.arxiv_2412_17003.MinimalSubpairsAndDet
public import Papers.arxiv_2412_17003.RobustnessAndMain

/-!
# Non-Vacuity Witnesses

Unconditional concrete witnesses showing that the hypotheses of the main definitions and theorems
in `Papers.arxiv_2412_17003` are jointly satisfiable.
-/

namespace Papers.arxiv_2412_17003

public section

/-- Concrete evaluation vector `α : Fin 1 ↪ ZMod 7` sending `0 ↦ 1`. -/
@[expose] def witnessAlpha : Fin 1 ↪ ZMod 7 where
  toFun _ := 1
  inj' a b _ := Subsingleton.elim a b

/-- Unconditional non-vacuity witness for `prop_determinant_implies_robustness`, `SubseqRobust`,
and `cor_ano_sec_ramp` at `(n, k) = (1, 1)` over `ZMod 7`. -/
theorem nonvacuity_witness :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∀ (s : ZMod 7) {ℓ : ℕ} (_hℓ : ℓ ≤ 0) (I : DistinctSeq 1 ℓ) (v : Fin ℓ → ZMod 7),
      (Finset.univ.filter fun c : Fin 0 → ZMod 7 ↦
        (fun j ↦ shamirShare witnessAlpha 1 s c (I j)) = v).card =
          Fintype.card (ZMod 7) ^ (0 - ℓ)) ∧
    (∀ {s₁ s₂ : ZMod 7} {c₁ c₂ : Fin 0 → ZMod 7} {A B : DistinctSeq 1 1},
      (fun j ↦ shamirShare witnessAlpha 1 s₁ c₁ (A j)) =
        (fun j ↦ shamirShare witnessAlpha 1 s₂ c₂ (B j)) →
      s₁ = s₂) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hα0 : ∀ i, witnessAlpha i ≠ 0 := fun _ ↦ one_ne_zero
  have hdet : ∀ I J : DistinctSeq 1 1,
      (minEqualSubpairs I J).card ≤ 1 → (vMatrix witnessAlpha 1 I J).det ≠ 0 := by
    intro I J _
    have hdet1 : (vMatrix witnessAlpha 1 I J).det = 1 := by
      rw [Matrix.det_apply']
      have huniq : ∀ σ : Equiv.Perm (Fin (2 * 1 - 1)), σ = 1 := by
        intro σ
        ext x
        have hx : x.val = 0 := by omega
        have hσx : (σ x).val = 0 := by omega
        exact hσx.trans hx.symm
      rw [Finset.sum_eq_single 1]
      · simp [vMatrix]
      · intro σ _ hne; exact absurd (huniq σ) hne
      · intro hnot; exact absurd (Finset.mem_univ 1) hnot
    rw [hdet1]
    exact one_ne_zero
  have hrob : SubseqRobust (rsCode witnessAlpha 1) (1 - (2 * 1 - 1)) :=
    prop_determinant_implies_robustness (n := 1) (k := 1) (by decide) (by decide) witnessAlpha hdet
  exact cor_ano_sec_ramp (n := 1) (k := 1) (by decide) (by decide) witnessAlpha hα0 hrob

end

end Papers.arxiv_2412_17003
