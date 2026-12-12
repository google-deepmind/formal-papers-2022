/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2202_13763.NonCausal

import PaperLib.LinearAlgebra.Matrix.PosDefScaling
import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# The linear matrix inequality of the regret synthesis and existence of minimisers

The Schur complement and strong duality steps in the proof of Theorem 1 of `arXiv:2202.13763v2`,
and the compactness argument which shows that the minima in Theorems 1 and 2 are attained.

## Main declarations

* `LTVSystem.lmi`: the block matrix of (12d) and of (19).
* `LTVSystem.lmi_posSemidef_iff`: the LMI in terms of the regret form `δᵀ(Φᵀ C Φ - O)δ`.
* `LTVSystem.exists_multiplier_iff`: strong duality for the inner maximisation in (11).
* `LTVSystem.exists_isLeast_response`: existence of minimisers over the system responses.
-/

public section

open Matrix

namespace Papers.arxiv_2202_13763

namespace LTVSystem

variable {T : ℕ} {n m r : Type*} [Fintype n] [Fintype m] [Fintype r] [DecidableEq n]
  [DecidableEq m]
variable (S : LTVSystem T n m r)

/-- The block matrix
```
[ x₀ᵀ O₁ x₀ + c   x₀ᵀ O₂ᵀ   x₀ᵀ Φ⁰ᵀ ]
[ O₂ x₀           O₃ + M    Φʷᵀ     ]
[ Φ⁰ x₀           Φʷ        C⁻¹     ]
```
of the LMIs (12d), where `c = -λω + γ` and `M = λ𝕀`, and (19), where `c = λ̄_T` and
`M = ∑ᵢ λ̄ᵢ 𝒫ᵢ₊₁`. -/
@[expose] noncomputable def lmi (x₀ : n → ℝ)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) (c : ℝ)
    (M : Matrix (Fin T × r) (Fin T × r) ℝ) :
    Matrix ((Unit ⊕ Fin T × r) ⊕ ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)))
      ((Unit ⊕ Fin T × r) ⊕ ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m))) ℝ :=
  fromBlocks
    (fromBlocks (Matrix.of fun _ _ ↦ x₀ ⬝ᵥ S.calO.toBlocks₁₁ *ᵥ x₀ + c)
      (replicateRow Unit (S.calO.toBlocks₂₁ *ᵥ x₀)) (replicateCol Unit (S.calO.toBlocks₂₁ *ᵥ x₀))
      (S.calO.toBlocks₂₂ + M))
    (fromRows (replicateRow Unit (Φ.toCols₁ *ᵥ x₀)) Φ.toCols₂ᵀ)
    (fromCols (replicateCol Unit (Φ.toCols₁ *ᵥ x₀)) Φ.toCols₂)
    S.calC⁻¹

omit [DecidableEq n] in
/-- Expansion of the quadratic form of a symmetric block matrix on `(t x₀, w)`. -/
lemma quad_elim {G : Matrix (n ⊕ Fin T × r) (n ⊕ Fin T × r) ℝ} (hG : G.IsHermitian)
    (x₀ : n → ℝ) (t : ℝ) (w : Fin T × r → ℝ) :
    Sum.elim (t • x₀) w ⬝ᵥ G *ᵥ Sum.elim (t • x₀) w =
      t ^ 2 * (x₀ ⬝ᵥ G.toBlocks₁₁ *ᵥ x₀) + 2 * t * ((G.toBlocks₂₁ *ᵥ x₀) ⬝ᵥ w) +
        w ⬝ᵥ G.toBlocks₂₂ *ᵥ w := by
  have h12 : G.toBlocks₁₂ = G.toBlocks₂₁ᵀ := by
    ext i j
    simpa [toBlocks₁₂, toBlocks₂₁] using (hG.apply (Sum.inl i) (Sum.inr j)).symm
  have hcross : x₀ ⬝ᵥ G.toBlocks₂₁ᵀ *ᵥ w = (G.toBlocks₂₁ *ᵥ x₀) ⬝ᵥ w := by
    rw [dotProduct_mulVec_comm, transpose_transpose]
  conv_lhs => rw [← fromBlocks_toBlocks G]
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim, h12]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
  rw [dotProduct_comm w (G.toBlocks₂₁ *ᵥ x₀)]
  ring

/-- **The LMI as a bound on the regret form** (Schur complement, as in the proof of Theorem 1). -/
theorem lmi_posSemidef_iff (x₀ : n → ℝ)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) (c : ℝ)
    {M : Matrix (Fin T × r) (Fin T × r) ℝ} (hM : M.IsSymm) :
    (S.lmi x₀ Φ c M).PosSemidef ↔ ∀ (t : ℝ) (w : Fin T × r → ℝ),
      Sum.elim (t • x₀) w ⬝ᵥ S.gap Φ *ᵥ Sum.elim (t • x₀) w ≤ c * t ^ 2 + w ⬝ᵥ M *ᵥ w := by
  classical
  have hCi : S.calC⁻¹.PosDef := S.calC_posDef.inv
  have hCC : S.calC⁻¹⁻¹ = S.calC :=
    Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp S.calC_posDef.isUnit)
  let _ : Invertible S.calC⁻¹ := hCi.isUnit.invertible
  set V := fromCols (replicateCol Unit (Φ.toCols₁ *ᵥ x₀)) Φ.toCols₂ with hV
  set A := fromBlocks (Matrix.of fun _ _ ↦ x₀ ⬝ᵥ S.calO.toBlocks₁₁ *ᵥ x₀ + c)
      (replicateRow Unit (S.calO.toBlocks₂₁ *ᵥ x₀)) (replicateCol Unit (S.calO.toBlocks₂₁ *ᵥ x₀))
      (S.calO.toBlocks₂₂ + M) with hA
  have hVH : fromRows (replicateRow Unit (Φ.toCols₁ *ᵥ x₀)) Φ.toCols₂ᵀ = Vᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, hV, transpose_fromCols, transpose_replicateCol]
  have hlmi : S.lmi x₀ Φ c M = fromBlocks A Vᴴ Vᴴᴴ S.calC⁻¹ := by
    rw [lmi, hVH, conjTranspose_conjTranspose]
  rw [hlmi, PosDef.fromBlocks₂₂ A Vᴴ hCi, hCC, conjTranspose_conjTranspose]
  have hO22 : S.calO.toBlocks₂₂.IsSymm := by
    ext i j
    simpa [toBlocks₂₂] using S.calO_isHermitian.apply (Sum.inr i) (Sum.inr j)
  have hAh : A.IsHermitian := by
    rw [hA, isHermitian_fromBlocks_iff]
    refine ⟨by ext; simp, ?_, ?_, ?_⟩
    · ext; simp
    · ext; simp
    · rw [isHermitian_iff_isSymm]
      exact hO22.add hM
  have hherm : (A - Vᴴ * S.calC * V).IsHermitian :=
    hAh.sub (isHermitian_conjTranspose_mul_mul V S.calC_posDef.isHermitian)
  have hVv : ∀ (t : ℝ) (w : Fin T × r → ℝ),
      V *ᵥ Sum.elim (fun _ ↦ t) w = Φ *ᵥ Sum.elim (t • x₀) w := fun t w ↦ by
    conv_rhs => rw [← fromCols_toCols Φ]
    rw [hV, fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, Matrix.mulVec_smul]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have hAv : ∀ (t : ℝ) (w : Fin T × r → ℝ),
      Sum.elim (fun _ ↦ t) w ⬝ᵥ A *ᵥ Sum.elim (fun _ ↦ t) w =
        Sum.elim (t • x₀) w ⬝ᵥ S.calO *ᵥ Sum.elim (t • x₀) w + c * t ^ 2 + w ⬝ᵥ M *ᵥ w := by
    intro t w
    rw [quad_elim S.calO_isHermitian, hA, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    have h1 : (replicateCol Unit (S.calO.toBlocks₂₁ *ᵥ x₀)) *ᵥ (fun _ ↦ t) =
        t • (S.calO.toBlocks₂₁ *ᵥ x₀) := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have h2 : (fun _ : Unit ↦ t) ⬝ᵥ replicateRow Unit (S.calO.toBlocks₂₁ *ᵥ x₀) *ᵥ w =
        t * ((S.calO.toBlocks₂₁ *ᵥ x₀) ⬝ᵥ w) := by
      simp [Matrix.mulVec, dotProduct]
    have h3 : (fun _ : Unit ↦ t) ⬝ᵥ
        (Matrix.of fun _ _ : Unit ↦ x₀ ⬝ᵥ S.calO.toBlocks₁₁ *ᵥ x₀ + c) *ᵥ (fun _ ↦ t) =
        t ^ 2 * (x₀ ⬝ᵥ S.calO.toBlocks₁₁ *ᵥ x₀ + c) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton]
      ring
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, h1, h2, h3,
      Matrix.add_mulVec, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm w (S.calO.toBlocks₂₁ *ᵥ x₀)]
    ring
  have hval : ∀ (t : ℝ) (w : Fin T × r → ℝ),
      Sum.elim (fun _ ↦ t) w ⬝ᵥ (A - Vᴴ * S.calC * V) *ᵥ Sum.elim (fun _ ↦ t) w =
        c * t ^ 2 + w ⬝ᵥ M *ᵥ w - Sum.elim (t • x₀) w ⬝ᵥ S.gap Φ *ᵥ Sum.elim (t • x₀) w := by
    intro t w
    rw [Matrix.sub_mulVec, dotProduct_sub, hAv, dotProduct_gap, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec_comm Vᵀ,
      transpose_transpose, hVv]
    ring
  constructor
  · intro h t w
    have := h.dotProduct_mulVec_nonneg (Sum.elim (fun _ ↦ t) w)
    rw [star_trivial, hval] at this
    linarith
  · intro h
    refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
    obtain ⟨t, w, rfl⟩ : ∃ (t : ℝ) (w : Fin T × r → ℝ), v = Sum.elim (fun _ ↦ t) w :=
      ⟨v (Sum.inl ()), v ∘ Sum.inr, by ext (u | q) <;> rfl⟩
    rw [star_trivial, hval]
    linarith [h t w]

/-- **Strong duality** for the inner maximisation in (11), a quadratic program with one quadratic
constraint (S-lemma, with Slater point `𝐰 = 0`). -/
theorem exists_multiplier_iff (x₀ : n → ℝ) {ω : ℝ} (hω : 0 < ω)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) (γ : ℝ) :
    (∀ w : Fin T × r → ℝ, w ⬝ᵥ w ≤ ω →
        Sum.elim x₀ w ⬝ᵥ S.gap Φ *ᵥ Sum.elim x₀ w ≤ γ) ↔
      ∃ l : ℝ, 0 ≤ l ∧ ∀ (t : ℝ) (w : Fin T × r → ℝ),
        Sum.elim (t • x₀) w ⬝ᵥ S.gap Φ *ᵥ Sum.elim (t • x₀) w ≤
          (-(l * ω) + γ) * t ^ 2 + l * (w ⬝ᵥ w) := by
  classical
  have hG := S.gap_isHermitian Φ
  set G := S.gap Φ
  have hG22 : G.toBlocks₂₂.IsSymm := by
    ext i j
    simpa [toBlocks₂₂] using hG.apply (Sum.inr i) (Sum.inr j)
  set a := G.toBlocks₂₁ *ᵥ x₀ with ha
  set α := x₀ ⬝ᵥ G.toBlocks₁₁ *ᵥ x₀ - γ with hα
  have hone : ∀ w : Fin T × r → ℝ, Sum.elim x₀ w ⬝ᵥ G *ᵥ Sum.elim x₀ w - γ =
      inhomogQuad G.toBlocks₂₂ a α w := fun w ↦ by
    have h := quad_elim hG x₀ 1 w
    rw [one_smul] at h
    rw [h, inhomogQuad_apply, hα, ha]
    ring
  have hball : ∀ w : Fin T × r → ℝ,
      inhomogQuad (1 : Matrix (Fin T × r) (Fin T × r) ℝ) 0 (-ω) w = w ⬝ᵥ w - ω := fun w ↦ by
    rw [inhomogQuad_apply, Matrix.one_mulVec, zero_dotProduct]
    ring
  have hS := sLemma_inhomog_lmi_iff (A := G.toBlocks₂₂) (B := 1) hG22 isSymm_one (a := a)
    (b := 0) (α := α) (β := -ω) ⟨0, by rw [hball]; simpa using hω⟩
  constructor
  · intro h
    obtain ⟨l, hl, hle⟩ := hS.mp fun w hw ↦ by
      rw [hball] at hw
      rw [← hone]
      linarith [h w (by linarith)]
    refine ⟨l, hl, fun t w ↦ ?_⟩
    have hz := (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hle).2
      (Sum.elim w fun _ ↦ t)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      sumElim_dotProduct_homogQuadMatrix_mulVec, sumElim_dotProduct_homogQuadMatrix_mulVec,
      Matrix.one_mulVec, zero_dotProduct, smul_eq_mul, hα, ha] at hz
    rw [quad_elim hG]
    linarith
  · rintro ⟨l, hl, h⟩ w hw
    have h1 := h 1 w
    rw [one_smul] at h1
    nlinarith

/-! ### Existence of minimisers -/

/-- The matrix `[Φ⁰ x₀, Φʷ]`, through which `Φ` enters the LMI. -/
@[expose] noncomputable def pencil (x₀ : n → ℝ) :
    Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ →ₗ[ℝ]
      Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ where
  toFun Φ := fromCols (replicateCol Unit (Φ.toCols₁ *ᵥ x₀)) Φ.toCols₂
  map_add' Φ Ψ := by
    ext i (u | q)
    · simp [Matrix.mulVec, dotProduct, toCols₁, add_mul, Finset.sum_add_distrib]
    · simp [toCols₂]
  map_smul' a Φ := by
    ext i (u | q)
    · simp [Matrix.mulVec, dotProduct, toCols₁, mul_assoc, Finset.mul_sum]
    · simp [toCols₂]

/-- The regret form as a function of `V = [Φ⁰ x₀, Φʷ]`. -/
@[expose] noncomputable def pencilForm (x₀ : n → ℝ)
    (V : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ) (t : ℝ)
    (w : Fin T × r → ℝ) : ℝ :=
  (V *ᵥ Sum.elim (fun _ ↦ t) w) ⬝ᵥ S.calC *ᵥ (V *ᵥ Sum.elim (fun _ ↦ t) w) -
    Sum.elim (t • x₀) w ⬝ᵥ S.calO *ᵥ Sum.elim (t • x₀) w

lemma pencilForm_pencil (x₀ : n → ℝ)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) (t : ℝ)
    (w : Fin T × r → ℝ) :
    S.pencilForm x₀ (pencil x₀ Φ) t w =
      Sum.elim (t • x₀) w ⬝ᵥ S.gap Φ *ᵥ Sum.elim (t • x₀) w := by
  have h : pencil x₀ Φ *ᵥ Sum.elim (fun _ ↦ t) w = Φ *ᵥ Sum.elim (t • x₀) w := by
    conv_rhs => rw [← fromCols_toCols Φ]
    change fromCols (replicateCol Unit (Φ.toCols₁ *ᵥ x₀)) Φ.toCols₂ *ᵥ _ = _
    rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, Matrix.mulVec_smul]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [pencilForm, h, dotProduct_gap]

lemma continuous_pencilForm (x₀ : n → ℝ) (t : ℝ) (w : Fin T × r → ℝ) :
    Continuous fun V ↦ S.pencilForm x₀ V t w := by
  simp only [pencilForm, dotProduct, Matrix.mulVec]
  fun_prop

/-- The linear space of differences of system responses. -/
private def directions :
    Submodule ℝ (Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) where
  carrier := {Φ | Φ.IsLowerBlockTriangularBy outTime distTime ∧ S.slpMatrix * Φ = 0}
  add_mem' := fun ⟨h1, h2⟩ ⟨h1', h2'⟩ ↦
    ⟨fun i j h ↦ by rw [Matrix.add_apply, h1 i j h, h1' i j h, add_zero],
      by rw [Matrix.mul_add, h2, h2', add_zero]⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, Matrix.mul_zero _⟩
  smul_mem' := fun a _ ⟨h1, h2⟩ ↦
    ⟨fun i j h ↦ by rw [Matrix.smul_apply, h1 i j h, smul_zero],
      by rw [Matrix.mul_smul, h2, smul_zero]⟩

omit [Fintype r] [DecidableEq m] in
/-- There is a system response, for example that of `𝒦 = 0`. -/
lemma exists_isSystemResponse : ∃ Φ, S.IsSystemResponse Φ :=
  ⟨_, S.isSystemResponse_response (K := 0) isBlockLowerTriangular_zero⟩

omit [Fintype r] [DecidableEq m] in
lemma isClosed_pencil_image [Finite r] (x₀ : n → ℝ) :
    IsClosed (pencil x₀ '' {Φ | S.IsSystemResponse Φ}) := by
  cases nonempty_fintype r
  obtain ⟨Φ₀, hΦ₀⟩ := S.exists_isSystemResponse
  have himage : pencil x₀ '' {Φ | S.IsSystemResponse Φ} =
      (fun V ↦ pencil x₀ Φ₀ + V) '' ((S.directions.map (pencil x₀) : Submodule ℝ _) : Set _) := by
    ext V
    constructor
    · rintro ⟨Φ, hΦ, rfl⟩
      refine ⟨pencil x₀ (Φ - Φ₀), ⟨Φ - Φ₀, ⟨fun i j h ↦ ?_, ?_⟩, rfl⟩, ?_⟩
      · rw [Matrix.sub_apply, hΦ.1 i j h, hΦ₀.1 i j h, sub_zero]
      · rw [Matrix.mul_sub, hΦ.2, hΦ₀.2, sub_self]
      · change pencil x₀ Φ₀ + pencil x₀ (Φ - Φ₀) = _
        rw [← map_add, add_sub_cancel]
    · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
      refine ⟨Φ₀ + D, ⟨fun i j h ↦ ?_, ?_⟩, map_add _ _ _⟩
      · rw [Matrix.add_apply, hΦ₀.1 i j h, hD.1 i j h, add_zero]
      · rw [Matrix.mul_add, hΦ₀.2, hD.2, add_zero]
  rw [himage]
  exact (Homeomorph.addLeft _).isClosedMap _ (Submodule.isClosed_of_finiteDimensional _)

/-- A bound on the regret form on a small ball bounds the entries of `[Φ⁰ x₀, Φʷ]`. -/
private lemma exists_entry_bound (x₀ : n → ℝ) {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    ∃ N : Unit ⊕ Fin T × r → ℝ,
      ∀ V, (∀ w : Fin T × r → ℝ, w ⬝ᵥ w ≤ ε → S.pencilForm x₀ V 1 w ≤ b) →
        ∀ i j, |V i j| ≤ N j := by
  classical
  obtain ⟨c, hc, hle⟩ := PaperLib.Matrix.PosDef.exists_pos_le_dotProduct_mulVec S.calC_posDef
  let β : (Fin T × r → ℝ) → ℝ := fun w ↦
    √((b + Sum.elim ((1 : ℝ) • x₀) w ⬝ᵥ S.calO *ᵥ Sum.elim ((1 : ℝ) • x₀) w) / c)
  have hβ : ∀ V, (∀ w : Fin T × r → ℝ, w ⬝ᵥ w ≤ ε → S.pencilForm x₀ V 1 w ≤ b) →
      ∀ w : Fin T × r → ℝ, w ⬝ᵥ w ≤ ε → ∀ i, |(V *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) w) i| ≤ β w := by
    intro V hV w hw i
    refine Real.abs_le_sqrt ?_
    have h1 := hV w hw
    rw [pencilForm] at h1
    have h2 := hle (V *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) w)
    have h3 := Finset.single_le_sum
      (f := fun j ↦ (V *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) w) j ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
    rw [le_div_iff₀ hc]
    nlinarith
  have hs := Real.sqrt_pos.mpr hε
  refine ⟨Sum.elim (fun _ ↦ β 0) fun q ↦ (β (Pi.single q √ε) + β 0) / √ε, ?_⟩
  intro V hV i j
  have h0 := hβ V hV 0 (by simpa using hε.le) i
  have hentry0 : (V *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) (0 : Fin T × r → ℝ)) i = V i (Sum.inl ()) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hentry0] at h0
  rcases j with u | q
  · exact h0
  · have hq := hβ V hV (Pi.single q √ε) (by simp [Real.mul_self_sqrt hε.le]) i
    have hentry : (V *ᵥ Sum.elim (fun _ ↦ (1 : ℝ)) (Pi.single q √ε)) i =
        V i (Sum.inl ()) + V i (Sum.inr q) * √ε := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hentry] at hq
    change |V i (Sum.inr q)| ≤ (β (Pi.single q √ε) + β 0) / √ε
    rw [le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
    have htri : V i (Sum.inr q) * √ε =
        (V i (Sum.inl ()) + V i (Sum.inr q) * √ε) - V i (Sum.inl ()) := by ring
    rw [htri]
    exact (abs_sub _ _).trans (add_le_add hq h0)

/-- **Existence of minimisers.**  A continuous objective of the multipliers `l` attains its minimum
over the pairs of a system response `Φ` and multipliers `l` which satisfy a closed condition on
`([Φ⁰ x₀, Φʷ], l)`, provided that bounding the objective bounds `l` and the regret form on a small
ball. -/
theorem exists_isLeast_response {κ : Type*} (x₀ : n → ℝ) {ε : ℝ} (hε : 0 < ε)
    {F : Set (Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ × (κ → ℝ))}
    (hF : IsClosed F) {obj : (κ → ℝ) → ℝ} (hobj : Continuous obj)
    (hne : ∃ Φ l, S.IsSystemResponse Φ ∧ (pencil x₀ Φ, l) ∈ F)
    (hbd : ∀ b : ℝ, ∃ c : ℝ, ∀ Φ l, S.IsSystemResponse Φ → (pencil x₀ Φ, l) ∈ F → obj l ≤ b →
      (∀ i, |l i| ≤ c) ∧ ∀ w : Fin T × r → ℝ, w ⬝ᵥ w ≤ ε →
        Sum.elim x₀ w ⬝ᵥ S.gap Φ *ᵥ Sum.elim x₀ w ≤ b) :
    ∃ v, IsLeast {v | ∃ Φ l, S.IsSystemResponse Φ ∧ (pencil x₀ Φ, l) ∈ F ∧ v = obj l} v := by
  obtain ⟨Φ₁, l₁, hΦ₁, hF₁⟩ := hne
  obtain ⟨c, hc⟩ := hbd (obj l₁)
  obtain ⟨N, hN⟩ := S.exists_entry_bound x₀ hε (obj l₁)
  let box : Set (Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun j ↦ Set.Icc (-N j) (N j)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let lbox : Set (κ → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-c) c
  have hlbox : IsCompact lbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let G := (pencil x₀ '' {Φ | S.IsSystemResponse Φ}) ×ˢ (Set.univ : Set (κ → ℝ)) ∩ F
  have hG : IsClosed G := ((S.isClosed_pencil_image x₀).prod isClosed_univ).inter hF
  have hmem : ∀ Φ l, S.IsSystemResponse Φ → (pencil x₀ Φ, l) ∈ F → obj l ≤ obj l₁ →
      (pencil x₀ Φ, l) ∈ (box ×ˢ lbox) ∩ G := by
    intro Φ l hΦ hl hv
    obtain ⟨h1, h2⟩ := hc Φ l hΦ hl hv
    refine ⟨⟨fun i _ j _ ↦ abs_le.mp (hN _ (fun w hw ↦ ?_) i j), fun i _ ↦ abs_le.mp (h1 i)⟩,
      ⟨⟨Φ, hΦ, rfl⟩, trivial⟩, hl⟩
    rw [pencilForm_pencil, one_smul]
    exact h2 w hw
  obtain ⟨⟨V, l⟩, ⟨-, ⟨⟨Φ, hΦ, hV⟩, -⟩, hl⟩, hmin⟩ :=
    ((hbox.prod hlbox).inter_right hG).exists_isMinOn ⟨_, hmem Φ₁ l₁ hΦ₁ hF₁ le_rfl⟩
      (hobj.comp continuous_snd).continuousOn
  change pencil x₀ Φ = V at hV
  subst hV
  refine ⟨obj l, ⟨Φ, l, hΦ, hl, rfl⟩, ?_⟩
  rintro _ ⟨Φ', l', hΦ', hl', rfl⟩
  rcases le_total (obj l') (obj l₁) with h | h
  · exact hmin (hmem Φ' l' hΦ' hl' h)
  · exact (hmin (hmem Φ₁ l₁ hΦ₁ hF₁ le_rfl)).trans h

end LTVSystem

end Papers.arxiv_2202_13763
