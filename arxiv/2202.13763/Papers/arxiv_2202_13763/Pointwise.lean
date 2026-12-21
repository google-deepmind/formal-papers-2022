/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2202_13763.QuadraticRelaxation
public import Papers.arxiv_2202_13763.Regret

import PaperLib.LinearAlgebra.Matrix.PosDefScaling

/-!
# Pointwise bounded disturbances

Theorem 2 of `arXiv:2202.13763v2`: the regret problem for disturbances which lie in an ellipsoid
`𝒲 = {w | wᵀ P w ≤ 1}` at every time step, and its semidefinite relaxation.

## Main declarations

* `LTVSystem.ellipsoid`: the disturbance set `𝒲^T` (Assumption 1).
* `LTVSystem.optRegretPWB`: the optimal regret `Regret*_PWB` (eq. (18)).
* `LTVSystem.IsFeasiblePWB`, `LTVSystem.sdpValuesPWB`: the SDP (19).
* `LTVSystem.regret_le_of_isFeasiblePWB`: every feasible point of (19) bounds the regret of its
  controller.  This is the bound behind Remark 2, since extra constraints only shrink the feasible
  set.
* `LTVSystem.exists_isLeast_worstRegretPWB`: `Regret*_PWB` is attained.
* `LTVSystem.optRegretPWB_sandwich`: Theorem 2.
-/

public section

open Matrix

namespace Papers.arxiv_2202_13763

namespace LTVSystem

variable {T : ℕ} {n m r : Type*} [Fintype n] [Fintype m] [Fintype r] [DecidableEq n]

/-- The set `𝒲^T` of disturbances with `w_kᵀ P w_k ≤ 1` for all `k` (Assumption 1). -/
@[expose] def ellipsoid (T : ℕ) (P : Matrix r r ℝ) : Set (Fin T × r → ℝ) :=
  {w | ∀ k, blk w k ⬝ᵥ P *ᵥ blk w k ≤ 1}

/-- The block diagonal matrix `𝒫_{i+1}` with `P` as its `i`-th diagonal block (counted from `0`) and
zeros elsewhere. -/
@[expose] def blockP (P : Matrix r r ℝ) (i : Fin T) : Matrix (Fin T × r) (Fin T × r) ℝ :=
  blkdiag (Pi.single i P)

variable (S : LTVSystem T n m r)

/-- The worst-case regret of the controller `𝒦` over the disturbances in `𝒲^T`. -/
@[expose] noncomputable def worstRegretPWB (K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ)
    (x₀ : n → ℝ) (P : Matrix r r ℝ) : ℝ :=
  sSup (S.regret K x₀ '' ellipsoid T P)

/-- The optimal dynamic regret `Regret*_PWB` (eq. (18)), minimised over the causal controllers
`𝐮 = 𝒦𝐱`. -/
@[expose] noncomputable def optRegretPWB (x₀ : n → ℝ) (P : Matrix r r ℝ) : ℝ :=
  sInf ((fun K ↦ S.worstRegretPWB K x₀ P) ''
    {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ | K.IsBlockLowerTriangular})

variable [DecidableEq m]

/-- Feasibility of `(Φ̄, λ̄)` for the SDP (19), with `λ̄ = (λ̄_0, …, λ̄_T)`. -/
@[expose] def IsFeasiblePWB (x₀ : n → ℝ) (P : Matrix r r ℝ)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ)
    (l : Fin (T + 1) → ℝ) : Prop :=
  (∀ i, 0 ≤ l i) ∧ S.IsSystemResponse Φ ∧
    (S.lmi x₀ Φ (l (Fin.last T)) (∑ i : Fin T, l i.castSucc • blockP P i)).PosSemidef

/-- The objective values `∑ᵢ λ̄_i` of the SDP (19). -/
@[expose] def sdpValuesPWB (x₀ : n → ℝ) (P : Matrix r r ℝ) : Set ℝ :=
  {v | ∃ Φ l, S.IsFeasiblePWB x₀ P Φ l ∧ v = ∑ i, l i}

/-! ### The matrices `𝒫ᵢ` -/

lemma dotProduct_blockP_mulVec (P : Matrix r r ℝ) (i : Fin T) (w : Fin T × r → ℝ) :
    w ⬝ᵥ blockP P i *ᵥ w = blk w i ⬝ᵥ P *ᵥ blk w i := by
  rw [blockP, dotProduct_blkdiag_mulVec, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, Matrix.zero_mulVec, dotProduct_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

omit [Fintype r] in
lemma blockP_isSymm {P : Matrix r r ℝ} (hP : P.IsSymm) (i : Fin T) : (blockP P i).IsSymm := by
  ext ⟨j, a⟩ ⟨k, b⟩
  by_cases h : j = k
  · subst h
    by_cases hi : j = i
    · subst hi
      simpa [blockP, blkdiag] using hP.apply a b
    · simp [blockP, blkdiag, hi]
  · simp [blockP, blkdiag, h, Ne.symm h]

lemma blockP_mul_blockP (P : Matrix r r ℝ) {i j : Fin T} (hij : i ≠ j) :
    blockP P i * blockP P j = 0 := by
  ext ⟨k, a⟩ ⟨l, b⟩
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun ⟨q, c⟩ _ ↦ ?_
  simp only [blockP, blkdiag, Matrix.of_apply]
  by_cases h1 : k = q
  · subst h1
    by_cases h2 : k = i
    · subst h2
      simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne h2]
  · simp [h1]

lemma dotProduct_sum_blockP_mulVec (P : Matrix r r ℝ) (l : Fin T → ℝ) (w : Fin T × r → ℝ) :
    w ⬝ᵥ (∑ i, l i • blockP P i) *ᵥ w = ∑ i, l i * (blk w i ⬝ᵥ P *ᵥ blk w i) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_blockP_mulVec]

omit [Fintype r] in
lemma sum_blockP_isSymm {P : Matrix r r ℝ} (hP : P.IsSymm) (l : Fin T → ℝ) :
    (∑ i, l i • blockP P i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (blockP_isSymm hP i).eq]

/-- The LMI of (19) as a bound on the regret form. -/
lemma isFeasiblePWB_iff (x₀ : n → ℝ) {P : Matrix r r ℝ} (hP : P.PosDef)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ)
    (l : Fin (T + 1) → ℝ) :
    S.IsFeasiblePWB x₀ P Φ l ↔ (∀ i, 0 ≤ l i) ∧ S.IsSystemResponse Φ ∧
      ∀ (t : ℝ) (w : Fin T × r → ℝ),
        Sum.elim (t • x₀) w ⬝ᵥ S.gap Φ *ᵥ Sum.elim (t • x₀) w ≤
          l (Fin.last T) * t ^ 2 + ∑ i : Fin T, l i.castSucc * (blk w i ⬝ᵥ P *ᵥ blk w i) := by
  have hPs : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  rw [IsFeasiblePWB, S.lmi_posSemidef_iff x₀ Φ _ (sum_blockP_isSymm hPs _)]
  simp only [dotProduct_sum_blockP_mulVec]

/-! ### Upper bounds -/

/-- **Weak duality**: every feasible point of (19) bounds the regret form on `𝒲^T`. -/
lemma form_le_of_isFeasiblePWB {x₀ : n → ℝ} {P : Matrix r r ℝ} (hP : P.PosDef)
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    {l : Fin (T + 1) → ℝ} (h : S.IsFeasiblePWB x₀ P Φ l) {w : Fin T × r → ℝ}
    (hw : w ∈ ellipsoid T P) : S.form Φ x₀ w ≤ ∑ i, l i := by
  obtain ⟨hl, -, hle⟩ := (S.isFeasiblePWB_iff x₀ hP Φ l).mp h
  have h1 := hle 1 w
  rw [one_smul] at h1
  have h2 : ∑ i : Fin T, l i.castSucc * (blk w i ⬝ᵥ P *ᵥ blk w i) ≤ ∑ i : Fin T, l i.castSucc :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hl _) (hw i)
  rw [Fin.sum_univ_castSucc]
  change _ ≤ _
  rw [form]
  linarith

/-- Every feasible point of (19), for example one which satisfies additional constraints as in
Remark 2, bounds the regret of its controller for all disturbances in `𝒲^T`. -/
theorem regret_le_of_isFeasiblePWB {x₀ : n → ℝ} {P : Matrix r r ℝ} (hP : P.PosDef)
    {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ} (hK : K.IsBlockLowerTriangular)
    {l : Fin (T + 1) → ℝ} (h : S.IsFeasiblePWB x₀ P (S.response K) l) {w : Fin T × r → ℝ}
    (hw : w ∈ ellipsoid T P) : S.regret K x₀ w ≤ ∑ i, l i := by
  rw [S.regret_eq hK]
  exact S.form_le_of_isFeasiblePWB hP h hw

omit [DecidableEq n] [Fintype n] in
lemma zero_mem_ellipsoid (P : Matrix r r ℝ) : (0 : Fin T × r → ℝ) ∈ ellipsoid T P := fun k ↦ by
  have : blk (0 : Fin T × r → ℝ) k = 0 := rfl
  rw [this, zero_dotProduct]
  exact zero_le_one

/-- **The last inequality of (20)**: if `𝒲^T` is contained in the ball `‖𝐰‖² ≤ ω`, then every value
of the SDP (12) is a value of the SDP (19). -/
lemma mem_sdpValuesPWB_of_mem_sdpValues [DecidableEq r] (hT : 0 < T) {x₀ : n → ℝ}
    {P : Matrix r r ℝ} (hP : P.PosDef) {ω : ℝ} (hω : ∀ w ∈ ellipsoid T P, w ⬝ᵥ w ≤ ω) {γ : ℝ}
    (hγ : γ ∈ S.sdpValues x₀ ω) : γ ∈ S.sdpValuesPWB x₀ P := by
  obtain ⟨Φ, l, hl, hΦ, hlmi⟩ := hγ
  rw [S.lmi_posSemidef_iff x₀ Φ _ (isSymm_one.smul l)] at hlmi
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hlmi
  have hω0 : 0 ≤ ω := by simpa using hω 0 (zero_mem_ellipsoid P)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  -- `(ω / T) P ⪰ 𝕀`
  have hPω : ∀ v : r → ℝ, v ⬝ᵥ v ≤ ω / T * (v ⬝ᵥ P *ᵥ v) := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hpos : 0 < v ⬝ᵥ P *ᵥ v := by simpa using hP.dotProduct_mulVec_pos hv
      set s := √((v ⬝ᵥ P *ᵥ v)⁻¹)
      have hs : s * s = (v ⬝ᵥ P *ᵥ v)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hpos.le)
      have hb : ∀ k, blk (fun p : Fin T × r ↦ s * v p.2) k = s • v := fun k ↦ rfl
      have h := hω (fun p ↦ s * v p.2) fun k ↦ by
        rw [hb, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, hs, inv_mul_cancel₀ hpos.ne']
      rw [dotProduct_eq_sum_blk] at h
      simp only [hb, dotProduct_smul, smul_dotProduct, smul_eq_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc s s, hs] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ hT']
      rw [← mul_assoc, mul_comm (T : ℝ), mul_assoc, inv_mul_le_iff₀ hpos] at h
      linarith
  have hlast : 0 ≤ -(l * ω) + γ := by
    have h1 := hlmi 1 0
    have h2 := S.form_nonneg hΦ.2 x₀ 0
    rw [form] at h2
    simp only [one_smul, one_pow, mul_one, dotProduct_zero, mul_zero, add_zero] at h1
    exact h2.trans h1
  refine ⟨Φ, Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ l * ω / T) (-(l * ω) + γ),
    (S.isFeasiblePWB_iff x₀ hP Φ _).mpr ⟨fun i ↦ ?_, hΦ, fun t w ↦ ?_⟩, ?_⟩
  · cases i using Fin.lastCases with
    | last => simpa using hlast
    | cast i => simpa using div_nonneg (mul_nonneg hl hω0) hT'.le
  · refine (hlmi t w).trans ?_
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine add_le_add le_rfl ?_
    rw [dotProduct_eq_sum_blk, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc l * (blk w k ⬝ᵥ blk w k) ≤ l * (ω / T * (blk w k ⬝ᵥ P *ᵥ blk w k)) :=
          mul_le_mul_of_nonneg_left (hPω _) hl
      _ = l * ω / T * (blk w k ⬝ᵥ P *ᵥ blk w k) := by ring
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-! ### The homogenised quadratic program -/

/-- The homogenised constraint matrices: `𝒫₁, …, 𝒫_T`, and the matrix of `α² ≤ 1`. -/
private def homD (P : Matrix r r ℝ) :
    Fin (T + 1) → Matrix (Unit ⊕ Fin T × r) (Unit ⊕ Fin T × r) ℝ :=
  Fin.snoc (α := fun _ ↦ Matrix (Unit ⊕ Fin T × r) (Unit ⊕ Fin T × r) ℝ)
    (fun i ↦ fromBlocks 0 0 0 (blockP P i)) (fromBlocks 1 0 0 0)

/-- The map `(α, 𝐰) ↦ (α x₀, 𝐰)`. -/
private def homMap [DecidableEq r] (T : ℕ) (x₀ : n → ℝ) :
    Matrix (n ⊕ Fin T × r) (Unit ⊕ Fin T × r) ℝ :=
  fromBlocks (replicateCol Unit x₀) 0 0 1

omit [DecidableEq n] [Fintype n] in
private lemma homMap_mulVec [DecidableEq r] (x₀ : n → ℝ) (t : ℝ) (w : Fin T × r → ℝ) :
    homMap T x₀ *ᵥ Sum.elim (fun _ ↦ t) w = Sum.elim (t • x₀) w := by
  rw [homMap, fromBlocks_mulVec]
  ext (i | i) <;> simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma homD_last (P : Matrix r r ℝ) (t : ℝ) (w : Fin T × r → ℝ) :
    Sum.elim (fun _ ↦ t) w ⬝ᵥ homD P (Fin.last T) *ᵥ Sum.elim (fun _ ↦ t) w = t ^ 2 := by
  simp [homD, fromBlocks_mulVec, dotProduct, sq]

private lemma homD_castSucc (P : Matrix r r ℝ) (i : Fin T) (t : ℝ) (w : Fin T × r → ℝ) :
    Sum.elim (fun _ ↦ t) w ⬝ᵥ homD P i.castSucc *ᵥ Sum.elim (fun _ ↦ t) w =
      blk w i ⬝ᵥ P *ᵥ blk w i := by
  rw [homD, Fin.snoc_castSucc, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp [dotProduct_blockP_mulVec]

omit [Fintype r] in
private lemma exists_elim (z : Unit ⊕ Fin T × r → ℝ) :
    ∃ (t : ℝ) (w : Fin T × r → ℝ), z = Sum.elim (fun _ ↦ t) w :=
  ⟨z (Sum.inl ()), z ∘ Sum.inr, by ext (u | q) <;> rfl⟩

omit [Fintype r] in
private lemma homD_isSymm {P : Matrix r r ℝ} (hP : P.IsSymm) (i : Fin (T + 1)) :
    (homD (T := T) P i).IsSymm := by
  cases i using Fin.lastCases with
  | last => simp [homD, Matrix.IsSymm, fromBlocks_transpose]
  | cast i => simp [homD, Matrix.IsSymm, fromBlocks_transpose, (blockP_isSymm hP i).eq]

/-- The matrices of the homogenised constraints commute: their pairwise products are `0`. -/
private lemma homD_commute (P : Matrix r r ℝ) :
    Pairwise fun i j ↦ Commute (homD (T := T) P i) (homD P j) := by
  have h : ∀ i j : Fin (T + 1), i ≠ j → homD P i * homD P j = 0 := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simp [homD, fromBlocks_multiply]
    | cast i =>
      cases j using Fin.lastCases with
      | last => simp [homD, fromBlocks_multiply]
      | cast j =>
        have hij' : i ≠ j := fun h ↦ hij (congrArg _ h)
        simp [homD, fromBlocks_multiply, blockP_mul_blockP P hij']
  intro i j hij
  change _ = _
  rw [h i j hij, h j i hij.symm]

private lemma homD_slater (P : Matrix r r ℝ) :
    ∃ z : Unit ⊕ Fin T × r → ℝ, ∀ i, z ⬝ᵥ homD P i *ᵥ z < (fun _ ↦ (1 : ℝ)) i :=
  ⟨0, fun i ↦ by simp⟩

omit [Fintype r] in
private lemma homD_comb [Finite r] {P : Matrix r r ℝ} (hP : P.PosDef) :
    ∃ μ : Fin (T + 1) → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i • homD (T := T) P i).PosDef := by
  cases nonempty_fintype r
  have hPs : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (homD_isSymm hPs i).eq]
  · obtain ⟨t, w, rfl⟩ := exists_elim z
    have hnn : ∀ k, 0 ≤ blk w k ⬝ᵥ P *ᵥ blk w k := fun k ↦ by
      simpa using hP.posSemidef.dotProduct_mulVec_nonneg (blk w k)
    rw [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
    simp only [one_smul]
    rw [Fin.sum_univ_castSucc, homD_last]
    simp only [homD_castSucc]
    by_cases ht : t = 0
    · have hw : w ≠ 0 := fun h ↦ hz (by ext (u | q) <;> simp [ht, h])
      obtain ⟨⟨k, i⟩, hki⟩ := Function.ne_iff.mp hw
      have hk : blk w k ≠ 0 := fun h ↦ hki (congrFun h i)
      have hpos : 0 < blk w k ⬝ᵥ P *ᵥ blk w k := by simpa using hP.dotProduct_mulVec_pos hk
      have := Finset.sum_pos' (fun k _ ↦ hnn k) ⟨k, Finset.mem_univ k, hpos⟩
      positivity
    · have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hnn k
      positivity

variable [DecidableEq r]

/-- The objective matrix of the homogenised quadratic program. -/
private noncomputable def homD₀ (x₀ : n → ℝ)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) :
    Matrix (Unit ⊕ Fin T × r) (Unit ⊕ Fin T × r) ℝ :=
  (homMap (r := r) T x₀)ᵀ * S.gap Φ * homMap (r := r) T x₀

private lemma homD₀_apply (x₀ : n → ℝ)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) (t : ℝ)
    (w : Fin T × r → ℝ) :
    Sum.elim (fun _ ↦ t) w ⬝ᵥ S.homD₀ x₀ Φ *ᵥ Sum.elim (fun _ ↦ t) w =
      Sum.elim (t • x₀) w ⬝ᵥ S.gap Φ *ᵥ Sum.elim (t • x₀) w := by
  rw [homD₀, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_comm (homMap T x₀)ᵀ,
    transpose_transpose, homMap_mulVec]

private lemma homD₀_posSemidef (x₀ : n → ℝ)
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.slpMatrix * Φ = S.calE) : (S.homD₀ x₀ Φ).PosSemidef := by
  have h := (S.gap_posSemidef hΦ).conjTranspose_mul_mul_same (homMap T x₀)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- The SDP (19) for a fixed `Φ` is the dual of the homogenised quadratic program. -/
private lemma isFeasiblePWB_iff_dual (x₀ : n → ℝ) {P : Matrix r r ℝ} (hP : P.PosDef)
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.IsSystemResponse Φ) (l : Fin (T + 1) → ℝ) :
    S.IsFeasiblePWB x₀ P Φ l ↔
      (∀ i, 0 ≤ l i) ∧ (∑ i, l i • homD P i - S.homD₀ x₀ Φ).PosSemidef := by
  have hPs : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  rw [S.isFeasiblePWB_iff x₀ hP]
  refine and_congr_right fun _ ↦ ?_
  have hval : ∀ (t : ℝ) (w : Fin T × r → ℝ),
      Sum.elim (fun _ ↦ t) w ⬝ᵥ (∑ i, l i • homD P i - S.homD₀ x₀ Φ) *ᵥ Sum.elim (fun _ ↦ t) w =
        l (Fin.last T) * t ^ 2 + ∑ i : Fin T, l i.castSucc * (blk w i ⬝ᵥ P *ᵥ blk w i) -
          Sum.elim (t • x₀) w ⬝ᵥ S.gap Φ *ᵥ Sum.elim (t • x₀) w := by
    intro t w
    rw [Matrix.sub_mulVec, dotProduct_sub, homD₀_apply, Matrix.sum_mulVec, dotProduct_sum]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [Fin.sum_univ_castSucc, homD_last]
    simp only [homD_castSucc]
    ring
  constructor
  · rintro ⟨-, h⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · refine IsHermitian.sub ?_ (S.homD₀_posSemidef x₀ hΦ.2).isHermitian
      rw [isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (homD_isSymm hPs i).eq]
    · obtain ⟨t, w, rfl⟩ := exists_elim z
      rw [star_trivial, hval, sub_nonneg]
      exact h t w
  · intro h
    refine ⟨hΦ, fun t w ↦ ?_⟩
    have := h.dotProduct_mulVec_nonneg (Sum.elim (fun _ ↦ t) w)
    rwa [star_trivial, hval, sub_nonneg] at this

omit [DecidableEq r] in
/-- Dehomogenisation: for `α² ≤ 1` the homogenised objective is dominated by the regret form at
`𝐰` or at `-𝐰`. -/
private lemma exists_dehomogenise (x₀ : n → ℝ)
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.slpMatrix * Φ = S.calE) {t : ℝ} (ht : t ^ 2 ≤ 1) {P : Matrix r r ℝ}
    {w : Fin T × r → ℝ} (hw : w ∈ ellipsoid T P) :
    ∃ w' ∈ ellipsoid T P,
      Sum.elim (t • x₀) w ⬝ᵥ S.gap Φ *ᵥ Sum.elim (t • x₀) w ≤ S.form Φ x₀ w' := by
  have hG := S.gap_isHermitian Φ
  have hX : 0 ≤ x₀ ⬝ᵥ (S.gap Φ).toBlocks₁₁ *ᵥ x₀ := by
    have h0 := S.form_nonneg hΦ x₀ 0
    have h1 := quad_elim hG x₀ 1 (0 : Fin T × r → ℝ)
    rw [one_smul] at h1
    rw [form, h1] at h0
    simpa using h0
  have hone : ∀ v, S.form Φ x₀ v = x₀ ⬝ᵥ (S.gap Φ).toBlocks₁₁ *ᵥ x₀ +
      2 * (((S.gap Φ).toBlocks₂₁ *ᵥ x₀) ⬝ᵥ v) + v ⬝ᵥ (S.gap Φ).toBlocks₂₂ *ᵥ v := fun v ↦ by
    have h1 := quad_elim hG x₀ 1 v
    rw [one_smul] at h1
    rw [form, h1]
    ring
  have htabs : |t| ≤ 1 := (sq_le_one_iff_abs_le_one t).mp ht
  set Y := ((S.gap Φ).toBlocks₂₁ *ᵥ x₀) ⬝ᵥ w with hY
  have hXt := mul_le_mul_of_nonneg_right ht hX
  have hYt : t * Y ≤ |Y| := by
    calc t * Y ≤ |t * Y| := le_abs_self _
      _ = |t| * |Y| := abs_mul _ _
      _ ≤ |Y| := mul_le_of_le_one_left (abs_nonneg _) htabs
  rcases le_total 0 Y with h | h
  · refine ⟨w, hw, ?_⟩
    rw [quad_elim hG, hone, ← hY]
    rw [abs_of_nonneg h] at hYt
    linarith
  · refine ⟨-w, fun k ↦ ?_, ?_⟩
    · have hneg : blk (-w) k = -blk w k := rfl
      rw [hneg, Matrix.mulVec_neg, neg_dotProduct_neg]
      exact hw k
    · rw [quad_elim hG, hone, Matrix.mulVec_neg, neg_dotProduct_neg, dotProduct_neg, ← hY]
      rw [abs_of_nonpos h] at hYt
      linarith

/-! ### Theorem 2 -/

omit [DecidableEq r] in
private lemma exists_ball_subset (T : ℕ) {P : Matrix r r ℝ} (hP : P.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin T × r → ℝ, w ⬝ᵥ w ≤ ε → w ∈ ellipsoid T P := by
  classical
  have hσ : 0 ≤ sigmaMax P := LinearMap.singularValues_nonneg _ _
  refine ⟨(sigmaMax P + 1)⁻¹, by positivity, fun w hw k ↦ ?_⟩
  have h1 : blk w k ⬝ᵥ blk w k ≤ w ⬝ᵥ w := by
    rw [dotProduct_eq_sum_blk w w]
    exact Finset.single_le_sum (f := fun k ↦ blk w k ⬝ᵥ blk w k)
      (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ k)
  calc blk w k ⬝ᵥ P *ᵥ blk w k ≤ sigmaMax P * (blk w k ⬝ᵥ blk w k) :=
        dotProduct_mulVec_le_sigmaMax hP.posSemidef _
    _ ≤ sigmaMax P * (sigmaMax P + 1)⁻¹ := mul_le_mul_of_nonneg_left (h1.trans hw) hσ
    _ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith

omit [DecidableEq r] in
private lemma isCompact_ellipsoid (T : ℕ) {P : Matrix r r ℝ} (hP : P.PosDef) :
    IsCompact (ellipsoid T P) := by
  obtain ⟨c, hc, hle⟩ := PaperLib.Matrix.PosDef.exists_pos_le_dotProduct_mulVec hP
  have hclosed : IsClosed (ellipsoid T P) := by
    simp only [ellipsoid, Set.ofPred_forall, blk, dotProduct, Matrix.mulVec]
    exact isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const
  have hbox : IsCompact (Set.univ.pi fun _ : Fin T × r ↦ Set.Icc (-√(1 / c)) √(1 / c)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun w hw ⟨k, i⟩ _ ↦ abs_le.mp (Real.abs_le_sqrt ?_)
  have h1 : w (k, i) ^ 2 ≤ ∑ j, blk w k j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ blk w k j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h2 := hle (blk w k)
  have h3 := hw k
  rw [le_div_iff₀ hc]
  nlinarith

omit [DecidableEq r] in
/-- The worst-case regret over `𝒲^T` is attained. -/
lemma exists_worstPWB (x₀ : n → ℝ) {P : Matrix r r ℝ} (hP : P.PosDef)
    {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ} (hK : K.IsBlockLowerTriangular) :
    ∃ w ∈ ellipsoid T P, S.worstRegretPWB K x₀ P = S.form (S.response K) x₀ w ∧
      ∀ w' ∈ ellipsoid T P, S.form (S.response K) x₀ w' ≤ S.form (S.response K) x₀ w := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_ellipsoid T hP).exists_isMaxOn ⟨0, zero_mem_ellipsoid P⟩
    (S.continuous_form (S.response K) x₀).continuousOn
  have hreg : ∀ w, S.regret K x₀ w = S.form (S.response K) x₀ w := S.regret_eq hK x₀
  refine ⟨w, hw, IsGreatest.csSup_eq ⟨⟨w, hw, hreg w⟩, ?_⟩, fun w' hw' ↦ hmax hw'⟩
  rintro _ ⟨w', hw', rfl⟩
  rw [hreg]
  exact hmax hw'

omit [Fintype r] [DecidableEq r] in
/-- The SDP (19) attains its minimum. -/
theorem exists_isLeast_sdpValuesPWB [Finite r] (x₀ : n → ℝ) {P : Matrix r r ℝ} (hP : P.PosDef) :
    ∃ v, IsLeast (S.sdpValuesPWB x₀ P) v := by
  classical
  cases nonempty_fintype r
  have hPs : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  let F : Set (Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ ×
      (Fin (T + 1) → ℝ)) := {p | (∀ i, 0 ≤ p.2 i) ∧ ∀ (t : ℝ) (w : Fin T × r → ℝ),
        S.pencilForm x₀ p.1 t w ≤ p.2 (Fin.last T) * t ^ 2 +
          ∑ i : Fin T, p.2 i.castSucc * (blk w i ⬝ᵥ P *ᵥ blk w i)}
  have hF : IsClosed F := by
    have h1 : IsClosed {p : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ ×
        (Fin (T + 1) → ℝ) | ∀ i, 0 ≤ p.2 i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {p : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ ×
        (Fin (T + 1) → ℝ) | ∀ (t : ℝ) (w : Fin T × r → ℝ),
          S.pencilForm x₀ p.1 t w ≤ p.2 (Fin.last T) * t ^ 2 +
            ∑ i : Fin T, p.2 i.castSucc * (blk w i ⬝ᵥ P *ᵥ blk w i)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t ↦ isClosed_iInter fun w ↦
        isClosed_le ((S.continuous_pencilForm x₀ t w).comp continuous_fst) (by fun_prop)
    exact h1.inter h2
  have hiff : ∀ Φ (l : Fin (T + 1) → ℝ), S.IsSystemResponse Φ →
      ((pencil x₀ Φ, l) ∈ F ↔ S.IsFeasiblePWB x₀ P Φ l) := fun Φ l hΦ ↦ by
    rw [S.isFeasiblePWB_iff x₀ hP]
    simp only [F, Set.mem_ofPred_eq, pencilForm_pencil]
    exact ⟨fun h ↦ ⟨h.1, hΦ, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  obtain ⟨ε, hε, hball⟩ := exists_ball_subset T hP
  obtain ⟨v, hv⟩ := S.exists_isLeast_response x₀ hε hF (obj := fun l ↦ ∑ i, l i) (by fun_prop)
    (by
      obtain ⟨Φ, hΦ⟩ := S.exists_isSystemResponse
      obtain ⟨d, ⟨l, hl, hpsd, -⟩, -⟩ := exists_isLeast_qcqpDualValues
        (isHermitian_iff_isSymm.mp (S.homD₀_posSemidef x₀ hΦ.2).isHermitian)
        (homD_slater (T := T) P) (homD_comb hP)
      exact ⟨Φ, l, hΦ, (hiff Φ l hΦ).mpr ((S.isFeasiblePWB_iff_dual x₀ hP hΦ l).mpr ⟨hl, hpsd⟩)⟩)
    (fun b ↦ ⟨b, fun Φ l hΦ hl hb ↦ ⟨fun i ↦ by
        rw [abs_of_nonneg (hl.1 i)]
        exact (Finset.single_le_sum (fun j _ ↦ hl.1 j) (Finset.mem_univ i)).trans hb,
      fun w hw ↦ (S.form_le_of_isFeasiblePWB hP ((hiff Φ l hΦ).mp hl) (hball w hw)).trans hb⟩⟩)
  refine ⟨v, ?_⟩
  convert hv using 1
  ext γ
  constructor
  · rintro ⟨Φ, l, h, rfl⟩
    exact ⟨Φ, l, h.2.1, (hiff _ _ h.2.1).mpr h, rfl⟩
  · rintro ⟨Φ, l, hΦ, hl, rfl⟩
    exact ⟨Φ, l, (hiff _ _ hΦ).mp hl, rfl⟩

omit [DecidableEq m] in
/-- `Regret*_PWB` is a minimum: some causal controller attains the smallest worst-case regret over
`𝒲^T`. -/
theorem exists_isLeast_worstRegretPWB
    (hE : ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ, L * S.calE = 1) (x₀ : n → ℝ)
    {P : Matrix r r ℝ} (hP : P.PosDef) :
    ∃ v, IsLeast ((fun K ↦ S.worstRegretPWB K x₀ P) ''
      {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ | K.IsBlockLowerTriangular}) v := by
  classical
  let F : Set (Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ ×
      (Unit → ℝ)) := {p | ∀ w ∈ ellipsoid T P, S.pencilForm x₀ p.1 1 w ≤ p.2 ()}
  have hF : IsClosed F := by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
      isClosed_le ((S.continuous_pencilForm x₀ 1 w).comp continuous_fst) (by fun_prop)
  have hiff : ∀ Φ (l : Unit → ℝ), (pencil x₀ Φ, l) ∈ F ↔
      ∀ w ∈ ellipsoid T P, S.form Φ x₀ w ≤ l () := fun Φ l ↦ by
    simp only [F, Set.mem_ofPred_eq, pencilForm_pencil, one_smul, form]
  obtain ⟨ε, hε, hball⟩ := exists_ball_subset T hP
  obtain ⟨v, ⟨Φ, l, hΦ, hl, rfl⟩, hmin⟩ := S.exists_isLeast_response x₀ hε hF
    (obj := fun l ↦ l ()) (by fun_prop)
    (by
      obtain ⟨w, -, -, hmax⟩ := S.exists_worstPWB x₀ hP
        (K := (0 : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ)) isBlockLowerTriangular_zero
      exact ⟨_, fun _ ↦ S.form (S.response 0) x₀ w,
        S.isSystemResponse_response isBlockLowerTriangular_zero, (hiff _ _).mpr hmax⟩)
    (fun b ↦ ⟨b, fun Φ l hΦ hl hb ↦ ⟨fun _ ↦ by
        rw [abs_of_nonneg ((S.form_nonneg hΦ.2 x₀ 0).trans
          ((hiff Φ l).mp hl 0 (zero_mem_ellipsoid P)))]
        exact hb,
      fun w hw ↦ ((hiff Φ l).mp hl w (hball w hw)).trans hb⟩⟩)
  have hlow : ∀ K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ, K.IsBlockLowerTriangular →
      l () ≤ S.worstRegretPWB K x₀ P := fun K hK ↦ by
    obtain ⟨w, -, hsup, hmax⟩ := S.exists_worstPWB x₀ hP hK
    rw [hsup]
    exact hmin ⟨S.response K, fun _ ↦ S.form (S.response K) x₀ w, S.isSystemResponse_response hK,
      (hiff _ _).mpr hmax, rfl⟩
  obtain ⟨L, -, -, hK, hresp⟩ := S.exists_controller hE hΦ
  refine ⟨l (), ⟨_, hK, ?_⟩, ?_⟩
  · refine le_antisymm ?_ (hlow _ hK)
    obtain ⟨w, hw, hsup, -⟩ := S.exists_worstPWB x₀ hP hK
    change S.worstRegretPWB _ x₀ P ≤ _
    rw [hsup, hresp]
    exact (hiff Φ l).mp hl w hw
  · rintro _ ⟨K, hK, rfl⟩
    exact hlow K hK

omit [DecidableEq r] in
/-- The lower bound of (20) for each causal controller, from Lemma 1. -/
lemma two_div_pi_mul_le_worstRegretPWB (x₀ : n → ℝ) {P : Matrix r r ℝ} (hP : P.PosDef) {γ : ℝ}
    (hγ : γ ∈ lowerBounds (S.sdpValuesPWB x₀ P))
    {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ} (hK : K.IsBlockLowerTriangular) :
    2 / Real.pi * γ ≤ S.worstRegretPWB K x₀ P := by
  classical
  have hPs : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  have hΦ := S.isSystemResponse_response hK
  obtain ⟨p, d, ⟨⟨z, hz, rfl⟩, -⟩, ⟨⟨l, hl, hpsd, rfl⟩, -⟩, hle⟩ :=
    two_div_pi_mul_dual_le (homD_isSymm (T := T) hPs) (homD_commute P) (homD_slater P)
      (homD_comb hP) (S.homD₀_posSemidef x₀ hΦ.2)
  have hγd : γ ≤ ∑ i, (fun _ ↦ (1 : ℝ)) i * l i :=
    hγ ⟨_, l, (S.isFeasiblePWB_iff_dual x₀ hP hΦ l).mpr ⟨hl, hpsd⟩, by simp⟩
  obtain ⟨t, w, rfl⟩ := exists_elim z
  have ht := hz (Fin.last T)
  rw [homD_last] at ht
  have hw : w ∈ ellipsoid T P := fun k ↦ by
    have := hz k.castSucc
    rwa [homD_castSucc] at this
  obtain ⟨w', hw', hdom⟩ := S.exists_dehomogenise x₀ hΦ.2 ht hw
  obtain ⟨w₁, -, hsup, hmax⟩ := S.exists_worstPWB x₀ hP hK
  rw [homD₀_apply] at hle
  rw [hsup]
  exact (mul_le_mul_of_nonneg_left hγd (by positivity)).trans
    (hle.trans (hdom.trans (hmax w' hw')))

/-- **Theorem 2.**  Let the disturbance satisfy `w_kᵀ P w_k ≤ 1` for all `k`, with `P ≻ 0`, and let
`ℰ` have a left inverse as in Theorem 1.  Then the SDP (19) has a minimum `γ̄*`, and

`(2/π) γ̄* ≤ Regret*_PWB ≤ γ̄* ≤ γ*`,

where `Regret*_PWB` is attained by a causal controller and `γ*` is the minimum of the SDP (12) for
any `ω` with `‖𝐰‖² ≤ ω` on `𝒲^T`.  Moreover, for every optimal solution `Φ̄*` of (19),
`𝒦̄* = Φ̄_u* L` with a left inverse `L` of `Φ̄_x*` (the inverse in the square case) is a causal
controller which incurs at most the regret `γ̄*` on `𝒲^T`. -/
theorem optRegretPWB_sandwich (hT : 0 < T)
    (hE : ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ, L * S.calE = 1) (x₀ : n → ℝ)
    {P : Matrix r r ℝ} (hP : P.PosDef) :
    ∃ v, IsLeast (S.sdpValuesPWB x₀ P) v ∧
      IsLeast ((fun K ↦ S.worstRegretPWB K x₀ P) ''
        {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ | K.IsBlockLowerTriangular})
        (S.optRegretPWB x₀ P) ∧
      2 / Real.pi * v ≤ S.optRegretPWB x₀ P ∧ S.optRegretPWB x₀ P ≤ v ∧
      (∀ ω γ, (∀ w ∈ ellipsoid T P, w ⬝ᵥ w ≤ ω) → IsLeast (S.sdpValues x₀ ω) γ → v ≤ γ) ∧
      ∀ Φ l, S.IsFeasiblePWB x₀ P Φ l → ∑ i, l i = v →
        ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ,
          L * Φ.toRows₁ = 1 ∧ (Fintype.card r = Fintype.card n → Φ.toRows₁ * L = 1) ∧
          (Φ.toRows₂ * L).IsBlockLowerTriangular ∧ S.response (Φ.toRows₂ * L) = Φ ∧
          ∀ w ∈ ellipsoid T P, S.regret (Φ.toRows₂ * L) x₀ w ≤ v := by
  obtain ⟨v, hv⟩ := S.exists_isLeast_sdpValuesPWB x₀ hP
  have hleast : IsLeast ((fun K ↦ S.worstRegretPWB K x₀ P) ''
      {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ | K.IsBlockLowerTriangular})
      (S.optRegretPWB x₀ P) := by
    obtain ⟨u, hu⟩ := S.exists_isLeast_worstRegretPWB hE x₀ hP
    rwa [optRegretPWB, hu.csInf_eq]
  have hrec : ∀ Φ l, S.IsFeasiblePWB x₀ P Φ l → ∑ i, l i = v →
      ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ,
        L * Φ.toRows₁ = 1 ∧ (Fintype.card r = Fintype.card n → Φ.toRows₁ * L = 1) ∧
        (Φ.toRows₂ * L).IsBlockLowerTriangular ∧ S.response (Φ.toRows₂ * L) = Φ ∧
        ∀ w ∈ ellipsoid T P, S.regret (Φ.toRows₂ * L) x₀ w ≤ v := by
    intro Φ l h hsum
    obtain ⟨L, h1, h2, h3, h4⟩ := S.exists_controller hE h.2.1
    refine ⟨L, h1, h2, h3, h4, fun w hw ↦ ?_⟩
    rw [← hsum]
    exact S.regret_le_of_isFeasiblePWB hP h3 (by rwa [h4]) hw
  refine ⟨v, hv, hleast, ?_, ?_,
    fun ω γ hω hγ ↦ hv.2 (S.mem_sdpValuesPWB_of_mem_sdpValues hT hP hω hγ.1), hrec⟩
  · obtain ⟨K, hK, hKv⟩ := hleast.1
    rw [← hKv]
    exact S.two_div_pi_mul_le_worstRegretPWB x₀ hP hv.2 hK
  · obtain ⟨Φ, l, h, hsum⟩ := hv.1
    obtain ⟨L, -, -, h3, -, hle⟩ := hrec Φ l h hsum.symm
    refine (hleast.2 ⟨_, h3, rfl⟩).trans (csSup_le ⟨_, 0, zero_mem_ellipsoid P, rfl⟩ ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hle w hw

end LTVSystem

end Papers.arxiv_2202_13763
