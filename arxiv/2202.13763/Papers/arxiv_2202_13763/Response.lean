/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2202_13763.System

/-!
# The system level parametrisation

Section III-B of `arXiv:2202.13763v2`: the closed loop of a causal controller `𝐮 = 𝒦𝐱`, its system
response `Φ = [Φ_x; Φ_u]`, the affine constraint (9), and the recovery of a causal controller from
a system response.

The paper prints eq. (7) as `𝐱 = (𝕀 - 𝒵(𝒜 - ℬ𝒦))⁻¹ δ`.  With `𝐮 = 𝒦𝐱` and the dynamics (1), the
closed loop is `𝐱 = (𝕀 - 𝒵(𝒜 + ℬ𝒦))⁻¹ ℰ δ`, which is what the constraint (9) encodes and what is
used here.

## Main declarations

* `LTVSystem.response`: the system response `Φ` of a controller `𝒦`.
* `LTVSystem.isTrajectory_feedback_iff`: the closed loop has the unique solution `𝐱 = Φ_x δ`.
* `LTVSystem.IsSystemResponse`: causal `Φ` satisfying the constraint (9).
* `LTVSystem.isSystemResponse_response`, `LTVSystem.exists_controller`: causal controllers and
  system responses correspond to each other, with `𝒦 = Φ_u Φ_x⁻¹`.
-/

public section

open Matrix

namespace Papers.arxiv_2202_13763

namespace LTVSystem

variable {T : ℕ} {n m r : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The time at which an entry of `[𝐱; 𝐮]` occurs. -/
@[expose] def outTime : (Fin (T + 1) × n) ⊕ (Fin (T + 1) × m) → Fin (T + 1) :=
  Sum.elim Prod.fst Prod.fst

/-- The time from which an entry of `δ = [x₀; 𝐰]` is available: `x₀` at time `0` and `w_k` at time
`k + 1`. -/
@[expose] def distTime : n ⊕ Fin T × r → Fin (T + 1) := Sum.elim (fun _ ↦ 0) fun q ↦ q.1.succ

variable (S : LTVSystem T n m r)

/-- The matrix `[𝕀 - 𝒵𝒜, -𝒵ℬ]` of the constraint (9). -/
@[expose] def slpMatrix :
    Matrix (Fin (T + 1) × n) ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) ℝ :=
  fromCols (1 - blockDownshift T n ℝ * S.calA) (-(blockDownshift T n ℝ * S.calB))

/-- `Φ` is a system response: it is causal (block lower triangular in time) and satisfies
`[𝕀 - 𝒵𝒜, -𝒵ℬ] Φ = ℰ` (eq. (9)). -/
@[expose] def IsSystemResponse
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) : Prop :=
  Φ.IsLowerBlockTriangularBy outTime distTime ∧ S.slpMatrix * Φ = S.calE

/-- The closed-loop state map `Φ_x = (𝕀 - 𝒵(𝒜 + ℬ𝒦))⁻¹ ℰ`. -/
@[expose] noncomputable def stateResponse (K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ) :
    Matrix (Fin (T + 1) × n) (n ⊕ Fin T × r) ℝ :=
  (1 - blockDownshift T n ℝ * (S.calA + S.calB * K))⁻¹ * S.calE

/-- The system response `Φ = [Φ_x; Φ_u]`, `Φ_u = 𝒦 Φ_x`, of the controller `𝐮 = 𝒦𝐱`. -/
@[expose] noncomputable def response (K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ) :
    Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ :=
  fromRows (S.stateResponse K) (K * S.stateResponse K)

/-! ### Causality bookkeeping -/

lemma blkdiag_isBlockLowerTriangular {κ μ : Type*} (M : Fin (T + 1) → Matrix κ μ ℝ) :
    (blkdiag M).IsBlockLowerTriangular := fun t τ i j h ↦ by
  simp [blkdiag, h.ne]

lemma causal_mul {ι κ μ : Type*} [Fintype κ] {f : ι → Fin (T + 1)} {g : κ → Fin (T + 1)}
    {h : μ → Fin (T + 1)} {M : Matrix ι κ ℝ} {N : Matrix κ μ ℝ}
    (hM : M.IsLowerBlockTriangularBy f g) (hN : N.IsLowerBlockTriangularBy g h) :
    (M * N).IsLowerBlockTriangularBy f h := fun i j hij ↦ by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge (f i) (g k) with hk | hk
  · rw [hM i k hk, zero_mul]
  · rw [hN k j (hk.trans_lt hij), mul_zero]

lemma isBlockLowerTriangular_one_sub {κ : Type*} [DecidableEq κ]
    {M : Matrix (Fin (T + 1) × κ) (Fin (T + 1) × κ) ℝ} (hM : M.IsBlockLowerTriangular) :
    (1 - M).IsBlockLowerTriangular := by
  rw [sub_eq_add_neg]
  exact isBlockLowerTriangular_one.add hM.neg

lemma calE_causal : S.calE.IsLowerBlockTriangularBy Prod.fst distTime := by
  rintro ⟨t, i⟩ (j | ⟨k, j⟩) h
  · exact absurd h (Fin.not_lt_zero _)
  · have h' : t ≠ k.succ := ne_of_lt h
    simp [calE, h']

lemma downshift_mul_strict {κ : Type*} {M : Matrix (Fin (T + 1) × n) (Fin (T + 1) × κ) ℝ}
    (hM : M.IsBlockLowerTriangular) :
    (blockDownshift T n ℝ * M).IsStrictBlockLowerTriangular :=
  (isStrictBlockLowerTriangular_blockDownshift T n ℝ).mul_left hM

lemma loop_strict {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    (blockDownshift T n ℝ * (S.calA + S.calB * K)).IsStrictBlockLowerTriangular :=
  downshift_mul_strict ((blkdiag_isBlockLowerTriangular _).add
    ((blkdiag_isBlockLowerTriangular _).mul hK))

lemma isUnit_one_sub_loop {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    IsUnit (1 - blockDownshift T n ℝ * (S.calA + S.calB * K)) :=
  (S.loop_strict hK).isUnit_one_sub

/-! ### From controllers to system responses -/

lemma loop_mul_stateResponse {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    (1 - blockDownshift T n ℝ * (S.calA + S.calB * K)) * S.stateResponse K = S.calE := by
  rw [stateResponse, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (S.isUnit_one_sub_loop hK)),
    Matrix.one_mul]

/-- The closed loop of the causal controller `𝐮 = 𝒦𝐱` with the dynamics (1) has exactly one
solution, `𝐱 = Φ_x δ` (eq. (7)). -/
theorem isTrajectory_feedback_iff [Fintype r]
    {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ} (hK : K.IsBlockLowerTriangular)
    (x₀ : n → ℝ) (w : Fin T × r → ℝ) (x : Fin (T + 1) × n → ℝ) :
    S.IsTrajectory x₀ (K *ᵥ x) w x ↔ x = S.stateResponse K *ᵥ Sum.elim x₀ w := by
  have hdet := (isUnit_iff_isUnit_det _).mp (S.isUnit_one_sub_loop hK)
  have hloop : S.IsTrajectory x₀ (K *ᵥ x) w x ↔
      (1 - blockDownshift T n ℝ * (S.calA + S.calB * K)) *ᵥ x = S.calE *ᵥ Sum.elim x₀ w := by
    rw [isTrajectory_iff, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add',
      ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  rw [hloop, stateResponse, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- The system response of a causal controller is causal and satisfies the constraint (9). -/
theorem isSystemResponse_response {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ}
    (hK : K.IsBlockLowerTriangular) : S.IsSystemResponse (S.response K) := by
  have hinv : (1 - blockDownshift T n ℝ * (S.calA + S.calB * K))⁻¹.IsBlockLowerTriangular :=
    IsBlockLowerTriangular.inv_of_isUnit (isBlockLowerTriangular_one_sub
      (S.loop_strict hK).isBlockLowerTriangular) (S.isUnit_one_sub_loop hK)
  have hx : (S.stateResponse K).IsLowerBlockTriangularBy Prod.fst distTime :=
    causal_mul (isBlockLowerTriangular_iff_isLowerBlockTriangularBy.mp hinv) S.calE_causal
  have hu : (K * S.stateResponse K).IsLowerBlockTriangularBy Prod.fst distTime :=
    causal_mul (isBlockLowerTriangular_iff_isLowerBlockTriangularBy.mp hK) hx
  refine ⟨?_, ?_⟩
  · rintro (p | p) q h
    · exact hx p q h
    · exact hu p q h
  · rw [← S.loop_mul_stateResponse hK, slpMatrix, response, fromCols_mul_fromRows]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel

/-! ### From system responses to controllers -/

lemma IsSystemResponse.toRows₁_eq
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.IsSystemResponse Φ) :
    Φ.toRows₁ = S.calE + blockDownshift T n ℝ * (S.calA * Φ.toRows₁ + S.calB * Φ.toRows₂) := by
  have h := hΦ.2
  rw [← fromRows_toRows Φ, slpMatrix, fromCols_mul_fromRows, Matrix.sub_mul, Matrix.one_mul,
    Matrix.neg_mul] at h
  rw [← h, Matrix.mul_add]
  simp only [Matrix.mul_assoc]
  abel

/-- If `ℰ` is left invertible, it has a causal left inverse. -/
lemma exists_causal_leftInverse [DecidableEq r]
    (hE : ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ, L * S.calE = 1) :
    ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ,
      L.IsLowerBlockTriangularBy distTime Prod.fst ∧ L * S.calE = 1 := by
  obtain ⟨L, hL⟩ := hE
  refine ⟨Matrix.of fun q p ↦ if distTime q = p.1 then L q p else 0, fun q p h ↦ ?_, ?_⟩
  · simp [h.ne]
  · have hzero : ∀ (p : Fin (T + 1) × n) q, p.1 ≠ distTime q → S.calE p q = 0 := by
      rintro p (j | q) h
      · have h' : p.1 ≠ 0 := h
        simp [calE, h']
      · have h' : p.1 ≠ q.1.succ := h
        simp [calE, h']
    ext q q'
    rw [Matrix.mul_apply]
    by_cases hqq : distTime q = distTime q'
    · rw [← hL, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 = distTime q'
      · simp [hp, hqq]
      · simp [hzero p q' hp]
    · rw [Matrix.one_apply_ne (fun h ↦ hqq (congrArg _ h))]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : p.1 = distTime q'
      · simp [hp, hqq]
      · simp [hzero p q' hp]

/-- **Recovery of the controller** (Section III-B): if `ℰ` is left invertible, then for every
system response `Φ` the matrix `Φ_x` has a causal left inverse `Φ_x⁻¹`, the controller
`𝒦 = Φ_u Φ_x⁻¹` is causal and `Φ` is its system response.  If `𝐱` and `δ` have the same dimension
(in particular if the disturbances and the states have the same dimension, as in the paper from
Section III-B on), `Φ_x⁻¹` is a two-sided inverse. -/
theorem exists_controller [Fintype r] [DecidableEq r]
    (hE : ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ, L * S.calE = 1)
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.IsSystemResponse Φ) :
    ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ,
      L * Φ.toRows₁ = 1 ∧ (Fintype.card r = Fintype.card n → Φ.toRows₁ * L = 1) ∧
        (Φ.toRows₂ * L).IsBlockLowerTriangular ∧ S.response (Φ.toRows₂ * L) = Φ := by
  obtain ⟨L₀, hL₀, hL₀E⟩ := S.exists_causal_leftInverse hE
  have hx : Φ.toRows₁.IsLowerBlockTriangularBy Prod.fst distTime := fun p q h ↦ hΦ.1 (Sum.inl p) q h
  have hu : Φ.toRows₂.IsLowerBlockTriangularBy Prod.fst distTime := fun p q h ↦ hΦ.1 (Sum.inr p) q h
  set Y := S.calA * Φ.toRows₁ + S.calB * Φ.toRows₂ with hY
  have hYc : Y.IsLowerBlockTriangularBy Prod.fst distTime := by
    have h1 := causal_mul (isBlockLowerTriangular_iff_isLowerBlockTriangularBy.mp
      (blkdiag_isBlockLowerTriangular (Fin.snoc (α := fun _ ↦ Matrix n n ℝ) S.A 0))) hx
    have h2 := causal_mul (isBlockLowerTriangular_iff_isLowerBlockTriangularBy.mp
      (blkdiag_isBlockLowerTriangular (Fin.snoc (α := fun _ ↦ Matrix n m ℝ) S.B 0))) hu
    intro p q h
    rw [hY, Matrix.add_apply, calA, calB, h1 p q h, h2 p q h, add_zero]
  have hYL : (Y * L₀).IsBlockLowerTriangular :=
    isBlockLowerTriangular_iff_isLowerBlockTriangularBy.mpr (causal_mul hYc hL₀)
  have hN : (-(blockDownshift T n ℝ * (Y * L₀))).IsStrictBlockLowerTriangular :=
    (downshift_mul_strict hYL).neg
  set M := 1 - -(blockDownshift T n ℝ * (Y * L₀)) with hM
  have hMu : IsUnit M := hN.isUnit_one_sub
  have hMdet := (isUnit_iff_isUnit_det _).mp hMu
  have hMinv : M⁻¹.IsBlockLowerTriangular :=
    IsBlockLowerTriangular.inv_of_isUnit (isBlockLowerTriangular_one_sub
      hN.isBlockLowerTriangular) hMu
  have hME : Φ.toRows₁ = M * S.calE := by
    rw [hM, sub_neg_eq_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hL₀E, Matrix.mul_one]
    exact hΦ.toRows₁_eq
  have hL : L₀ * M⁻¹ * Φ.toRows₁ = 1 := by
    rw [hME, Matrix.mul_assoc, ← Matrix.mul_assoc M⁻¹, Matrix.nonsing_inv_mul _ hMdet,
      Matrix.one_mul, hL₀E]
  have hK : (Φ.toRows₂ * (L₀ * M⁻¹)).IsBlockLowerTriangular :=
    isBlockLowerTriangular_iff_isLowerBlockTriangularBy.mpr (causal_mul hu (causal_mul hL₀
      (isBlockLowerTriangular_iff_isLowerBlockTriangularBy.mp hMinv)))
  refine ⟨L₀ * M⁻¹, hL, fun hcard ↦ ?_, hK, ?_⟩
  · have hdim : Fintype.card (n ⊕ Fin T × r) = Fintype.card (Fin (T + 1) × n) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
      ring
    exact (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hdim).mp hL
  · have hKx : Φ.toRows₂ * (L₀ * M⁻¹) * Φ.toRows₁ = Φ.toRows₂ := by
      rw [Matrix.mul_assoc, hL, Matrix.mul_one]
    have hstate : S.stateResponse (Φ.toRows₂ * (L₀ * M⁻¹)) = Φ.toRows₁ := by
      have hdet := (isUnit_iff_isUnit_det _).mp (S.isUnit_one_sub_loop hK)
      have hloop : (1 - blockDownshift T n ℝ * (S.calA + S.calB * (Φ.toRows₂ * (L₀ * M⁻¹)))) *
          Φ.toRows₁ = S.calE := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.add_mul,
          Matrix.mul_assoc S.calB, hKx, sub_eq_iff_eq_add]
        exact hΦ.toRows₁_eq
      rw [stateResponse, ← hloop, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mul]
    rw [response, hstate, hKx, fromRows_toRows]

end LTVSystem

end Papers.arxiv_2202_13763
