/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2202_13763.Pointwise

/-!
# State and input constraints

Section IV-B of `arXiv:2202.13763v2`: the second-order cone condition (21) on the system response
guarantees the constraints `H_x x_k ≤ 𝟏` and `H_u u_k ≤ 𝟏` for all disturbances in `𝒲^T`.

## Main declarations

* `LTVSystem.constraintMatrix`: `H_z = blkdiag(𝕀 ⊗ H_x, 𝕀 ⊗ H_u)`.
* `LTVSystem.IsTightened`: the condition (21).
* `LTVSystem.constraint_le_one`: (21) implies `[H_z]_{i,:} Φ δ ≤ 1` on `𝒲^T`.
* `LTVSystem.state_input_constraints`: the closed loop satisfies the constraints.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2202_13763

namespace LTVSystem

variable {T : ℕ} {n m r p q : Type*} [Fintype n] [Fintype m] [Fintype r] [DecidableEq r]

/-- `H_z = blkdiag(𝕀 ⊗ H_x, 𝕀 ⊗ H_u)`. -/
@[expose] def constraintMatrix (T : ℕ) (Hx : Matrix p n ℝ) (Hu : Matrix q m ℝ) :
    Matrix ((Fin (T + 1) × p) ⊕ (Fin (T + 1) × q)) ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) ℝ :=
  fromBlocks (blkdiag fun _ ↦ Hx) 0 0 (blkdiag fun _ ↦ Hu)

/-- The second-order cone condition (21) for one row `h` of the constraint matrix:
`h Φ⁰ x₀ + ∑ⱼ ‖h [[Φʷ]]_{:,j} P^{-1/2}‖ ≤ 1`. -/
@[expose] noncomputable def IsTightened (P : Matrix r r ℝ) (x₀ : n → ℝ)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ)
    (h : (Fin (T + 1) × n) ⊕ (Fin (T + 1) × m) → ℝ) : Prop :=
  h ⬝ᵥ Φ.toCols₁ *ᵥ x₀ +
    ∑ j, ‖WithLp.toLp 2 (blk (h ᵥ* Φ.toCols₂) j ᵥ* (CFC.sqrt P)⁻¹)‖ ≤ 1

/-- The dual norm bound `gᵀ w ≤ ‖gᵀ P^{-1/2}‖` for `wᵀ P w ≤ 1`. -/
lemma dotProduct_le_norm_vecMul_inv_sqrt {P : Matrix r r ℝ} (hP : P.PosDef) (g w : r → ℝ)
    (hw : w ⬝ᵥ P *ᵥ w ≤ 1) : g ⬝ᵥ w ≤ ‖WithLp.toLp 2 (g ᵥ* (CFC.sqrt P)⁻¹)‖ := by
  set R := CFC.sqrt P with hR
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hRh : Rᵀ = R := by
    have := (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hdet : IsUnit R.det := by
    have h := (isUnit_iff_isUnit_det _).mp hP.isUnit
    rw [← hRR, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h1 : g ⬝ᵥ w = (g ᵥ* R⁻¹) ⬝ᵥ (R *ᵥ w) := by
    rw [← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have h2 : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) ≤ 1 := by
    rw [dotProduct_mulVec_comm, hRh, Matrix.mulVec_mulVec, hRR, dotProduct_comm]
    exact hw
  have h3 : ‖WithLp.toLp 2 (R *ᵥ w)‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa [dotProduct, sq] using h2⟩
  have h4 := real_inner_le_norm (WithLp.toLp 2 (R *ᵥ w)) (WithLp.toLp 2 (g ᵥ* R⁻¹))
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h4
  rw [h1]
  exact h4.trans (mul_le_of_le_one_left (norm_nonneg _) h3)

/-- **Constraint tightening** (eq. (21)): the second-order cone condition implies the row constraint
`h Φ δ ≤ 1` for all disturbances in `𝒲^T`. -/
theorem constraint_le_one {P : Matrix r r ℝ} (hP : P.PosDef) {x₀ : n → ℝ}
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    {h : (Fin (T + 1) × n) ⊕ (Fin (T + 1) × m) → ℝ} (hh : IsTightened P x₀ Φ h)
    {w : Fin T × r → ℝ} (hw : w ∈ ellipsoid T P) : h ⬝ᵥ Φ *ᵥ Sum.elim x₀ w ≤ 1 := by
  refine le_trans ?_ hh
  conv_lhs => rw [← fromCols_toCols Φ]
  rw [fromCols_mulVec_sumElim, dotProduct_add, dotProduct_mulVec h Φ.toCols₂,
    dotProduct_eq_sum_blk]
  exact add_le_add le_rfl
    (Finset.sum_le_sum fun j _ ↦ dotProduct_le_norm_vecMul_inv_sqrt hP _ _ (hw j))

variable [DecidableEq n] (S : LTVSystem T n m r)

/-- If every row of `H_z` satisfies (21) for the system response of the causal controller `𝒦`, then
the closed-loop trajectory `𝐱` with `𝐮 = 𝒦𝐱` satisfies `H_x x_k ≤ 𝟏` and `H_u u_k ≤ 𝟏` at all times
and for all disturbances in `𝒲^T`. -/
theorem state_input_constraints {P : Matrix r r ℝ} (hP : P.PosDef) {x₀ : n → ℝ}
    {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ} (hK : K.IsBlockLowerTriangular)
    (Hx : Matrix p n ℝ) (Hu : Matrix q m ℝ)
    (hH : ∀ i, IsTightened P x₀ (S.response K) (constraintMatrix T Hx Hu i))
    {w : Fin T × r → ℝ} (hw : w ∈ ellipsoid T P) {x : Fin (T + 1) × n → ℝ}
    (hx : S.IsTrajectory x₀ (K *ᵥ x) w x) (k : Fin (T + 1)) :
    (∀ i, (Hx *ᵥ blk x k) i ≤ 1) ∧ ∀ i, (Hu *ᵥ blk (K *ᵥ x) k) i ≤ 1 := by
  have hresp : S.response K *ᵥ Sum.elim x₀ w = Sum.elim x (K *ᵥ x) := by
    rw [(S.isTrajectory_feedback_iff hK x₀ w x).mp hx, response, fromRows_mulVec,
      Matrix.mulVec_mulVec]
  have hrow : ∀ i, (constraintMatrix T Hx Hu *ᵥ Sum.elim x (K *ᵥ x)) i ≤ 1 := fun i ↦ by
    rw [← hresp]
    exact constraint_le_one hP (hH i) hw
  have hmul : constraintMatrix T Hx Hu *ᵥ Sum.elim x (K *ᵥ x) =
      Sum.elim (blkdiag (fun _ ↦ Hx) *ᵥ x) (blkdiag (fun _ ↦ Hu) *ᵥ (K *ᵥ x)) := by
    simp [constraintMatrix, fromBlocks_mulVec]
  rw [hmul] at hrow
  constructor
  · intro i
    have h := hrow (Sum.inl (k, i))
    have h' := congrFun (blk_blkdiag_mulVec (fun _ : Fin (T + 1) ↦ Hx) x k) i
    rw [← h']
    exact h
  · intro i
    have h := hrow (Sum.inr (k, i))
    have h' := congrFun (blk_blkdiag_mulVec (fun _ : Fin (T + 1) ↦ Hu) (K *ᵥ x) k) i
    rw [← h']
    exact h

end LTVSystem

end Papers.arxiv_2202_13763
