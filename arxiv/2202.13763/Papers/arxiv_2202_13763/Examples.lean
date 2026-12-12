/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2202_13763.Constraints

/-!
# Checks on the hypotheses and on one printed claim

* `LTVSystem.exists_leftInverse_calE`: `ℰ` has a left inverse as soon as every `E_k` has one, so the
  hypothesis of Theorems 1 and 2 holds in particular when all `E_k` are invertible.
* `scalarSystem`, `scalarSystem_regret`: a scalar system to which both theorems apply.
* `norm_sq_epigraph_counterexample`: the equivalence `‖N‖² ≤ γ ↔ N ⪯ γ𝕀` printed after (17) of
  `arXiv:2202.13763v2` fails for `N = 2𝕀`, `γ = 2`.  The repaired form is
  `LTVSystem.epigraph_iff`.
-/

public section

open Matrix

namespace Papers.arxiv_2202_13763

/-- `ℰ` has a left inverse if every `E_k` has one. -/
theorem LTVSystem.exists_leftInverse_calE {T : ℕ} {n m r : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq r] (S : LTVSystem T n m r)
    (hE : ∀ k, ∃ L : Matrix r n ℝ, L * S.E k = 1) :
    ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ, L * S.calE = 1 := by
  choose L hL using hE
  refine ⟨Matrix.of fun q p ↦ Sum.elim (fun i ↦ if p.1 = 0 then (1 : Matrix n n ℝ) i p.2 else 0)
    (fun q ↦ if p.1 = q.1.succ then L q.1 q.2 p.2 else 0) q, ?_⟩
  ext (i | ⟨k, i⟩) (j | ⟨l, j⟩)
  · simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel, Matrix.one_apply]
  · simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel]
  · simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel,
      (Fin.succ_ne_zero k).symm]
  · have h := congrFun (congrFun (hL k) i) j
    rw [Matrix.mul_apply] at h
    by_cases hkl : k = l
    · subst hkl
      simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel, h,
        Matrix.one_apply]
    · simp [Matrix.mul_apply, calE, Fintype.sum_prod_type, Finset.sum_ite_irrel, hkl,
        Ne.symm hkl]

/-- The scalar system `x₁ = x₀ + u₀ + w₀` with unit costs over the horizon `T = 1`. -/
@[expose] def scalarSystem : LTVSystem 1 Unit Unit Unit where
  A _ := 1
  B _ := 1
  E _ := 1
  Q _ := 1
  R _ := 1
  Q_posDef _ := PosDef.one
  R_posDef _ := PosDef.one

/-- Theorems 1 and 2 apply to the scalar system, with `ω = 1` and `P = 1`. -/
theorem scalarSystem_regret (x₀ : Unit → ℝ) :
    IsLeast (scalarSystem.sdpValues x₀ 1) (scalarSystem.optRegret x₀ 1) ∧
      ∃ v, IsLeast (scalarSystem.sdpValuesPWB x₀ 1) v ∧
        2 / Real.pi * v ≤ scalarSystem.optRegretPWB x₀ 1 ∧ scalarSystem.optRegretPWB x₀ 1 ≤ v ∧
        v ≤ scalarSystem.optRegret x₀ 1 := by
  have hE := scalarSystem.exists_leftInverse_calE fun _ ↦ ⟨1, one_mul _⟩
  obtain ⟨γ, h1, h2, -⟩ := scalarSystem.optRegret_eq_sdp one_pos hE x₀ one_pos
  obtain ⟨v, h3, -, h4, h5, h6, -⟩ := scalarSystem.optRegretPWB_sandwich one_pos hE x₀
    (P := 1) PosDef.one
  rw [h2]
  refine ⟨h1, v, h3, h4, h5, h6 1 γ (fun w hw ↦ ?_) h1⟩
  have h := hw 0
  rw [Matrix.one_mulVec] at h
  rw [dotProduct_eq_sum_blk, Fin.sum_univ_one]
  exact h

/-- The printed equivalence `‖N‖² ≤ γ ↔ N ⪯ γ𝕀` fails for `N = 2𝕀` and `γ = 2`. -/
theorem norm_sq_epigraph_counterexample :
    let N : Matrix Unit Unit ℝ := (2 : ℝ) • 1
    N.PosSemidef ∧ ((2 : ℝ) • (1 : Matrix Unit Unit ℝ) - N).PosSemidef ∧ ¬ sigmaMax N ^ 2 ≤ 2 := by
  intro N
  have hN : N.PosSemidef := PosSemidef.one.smul zero_le_two
  refine ⟨hN, by simpa [N] using PosSemidef.zero, ?_⟩
  obtain ⟨x, hx, h⟩ := exists_dotProduct_mulVec_eq_sigmaMax hN
  have h2 : x ⬝ᵥ N *ᵥ x = 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hx, smul_eq_mul, mul_one]
  rw [← h, h2]
  norm_num

end Papers.arxiv_2202_13763
