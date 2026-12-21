/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2202_13763.Response

/-!
# The optimal non-causal controller and the dynamic regret

Section III-A of `arXiv:2202.13763v2`: the cost-optimal input sequence in hindsight and its cost
`J*(δ) = δᵀ O δ`, and the quadratic form of the dynamic regret of a causal controller (eq. (10)).

## Main declarations

* `LTVSystem.optCost`: `J*(x₀, 𝐰) = min_𝐮 J(x₀, 𝐮, 𝐰)` (eq. (4)).
* `LTVSystem.calF`, `LTVSystem.calG`, `LTVSystem.state_eq`: `𝐱 = F𝐮 + Gδ`.
* `LTVSystem.optInput`, `LTVSystem.calO`: `𝐮̃* = -(ℛ + Fᵀ𝒬F)⁻¹Fᵀ𝒬Gδ` (eq. (5)) and
  `O = Gᵀ(𝒬⁻¹ + Fℛ⁻¹Fᵀ)⁻¹G` (eq. (6)).
* `LTVSystem.isLeast_cost`: `J*` is attained at `𝐮̃*` and equals `δᵀ O δ`.
* `LTVSystem.regret`, `LTVSystem.regret_eq`: the regret is `δᵀ(Φᵀ C Φ - O)δ`.
-/

public section

open Matrix

namespace Papers.arxiv_2202_13763

namespace LTVSystem

variable {T : ℕ} {n m r : Type*} [Fintype n] [Fintype m] [Fintype r] [DecidableEq n]
variable (S : LTVSystem T n m r)

/-- The optimal non-causal cost `J*(x₀, 𝐰) = min_𝐮 J(x₀, 𝐮, 𝐰)` (eq. (4)).  The infimum is attained,
see `isLeast_cost`. -/
@[expose] noncomputable def optCost (x₀ : n → ℝ) (w : Fin T × r → ℝ) : ℝ :=
  ⨅ u : Fin (T + 1) × m → ℝ, S.cost x₀ u w

/-- The matrix `F` in `𝐱 = F𝐮 + Gδ`. -/
@[expose] noncomputable def calF : Matrix (Fin (T + 1) × n) (Fin (T + 1) × m) ℝ :=
  (1 - blockDownshift T n ℝ * S.calA)⁻¹ * (blockDownshift T n ℝ * S.calB)

/-- The matrix `G` in `𝐱 = F𝐮 + Gδ`. -/
@[expose] noncomputable def calG : Matrix (Fin (T + 1) × n) (n ⊕ Fin T × r) ℝ :=
  (1 - blockDownshift T n ℝ * S.calA)⁻¹ * S.calE

omit [Fintype r] in
lemma isUnit_det_one_sub : IsUnit (1 - blockDownshift T n ℝ * S.calA).det :=
  (isUnit_iff_isUnit_det _).mp
    (downshift_mul_strict (blkdiag_isBlockLowerTriangular _)).isUnit_one_sub

/-- The state sequence is `𝐱 = F𝐮 + Gδ`. -/
theorem state_eq (x₀ : n → ℝ) (u : Fin (T + 1) × m → ℝ) (w : Fin T × r → ℝ) :
    S.state x₀ u w = S.calF *ᵥ u + S.calG *ᵥ Sum.elim x₀ w := by
  have h := (S.isTrajectory_iff x₀ u w _).mp (S.isTrajectory_state x₀ u w)
  set x := S.state x₀ u w
  have h' : (1 - blockDownshift T n ℝ * S.calA) *ᵥ x =
      (blockDownshift T n ℝ * S.calB) *ᵥ u + S.calE *ᵥ Sum.elim x₀ w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add', ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← add_assoc]
    exact h
  rw [calF, calG, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec _ _ S.calE, ← Matrix.mulVec_add,
    ← h', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ S.isUnit_det_one_sub, Matrix.one_mulVec]

variable [DecidableEq m]

/-- The matrix `O = Gᵀ(𝒬⁻¹ + Fℛ⁻¹Fᵀ)⁻¹G` of the optimal non-causal cost (eq. (6)). -/
@[expose] noncomputable def calO : Matrix (n ⊕ Fin T × r) (n ⊕ Fin T × r) ℝ :=
  S.calGᵀ * (S.calQ⁻¹ + S.calF * S.calR⁻¹ * S.calFᵀ)⁻¹ * S.calG

/-- The optimal non-causal input sequence `𝐮̃* = -(ℛ + Fᵀ𝒬F)⁻¹Fᵀ𝒬Gδ` (eq. (5)). -/
@[expose] noncomputable def optInput (x₀ : n → ℝ) (w : Fin T × r → ℝ) : Fin (T + 1) × m → ℝ :=
  -((S.calR + S.calFᵀ * S.calQ * S.calF)⁻¹ *ᵥ
    (S.calFᵀ *ᵥ (S.calQ *ᵥ (S.calG *ᵥ Sum.elim x₀ w))))

omit [Fintype r] [DecidableEq m] in
lemma hess_posDef : (S.calR + S.calFᵀ * S.calQ * S.calF).PosDef := by
  have h := S.calQ_posDef.posSemidef.conjTranspose_mul_mul_same S.calF
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact S.calR_posDef.add_posSemidef h

omit [Fintype r] in
/-- The Woodbury identity used for eq. (6). -/
lemma woodbury : (S.calQ⁻¹ + S.calF * S.calR⁻¹ * S.calFᵀ)⁻¹ =
    S.calQ - S.calQ * S.calF * (S.calR + S.calFᵀ * S.calQ * S.calF)⁻¹ * S.calFᵀ * S.calQ := by
  have hQ := S.calQ_posDef.isUnit
  have hR := S.calR_posDef.isUnit
  have hQi : S.calQ⁻¹⁻¹ = S.calQ :=
    Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ)
  have hRi : S.calR⁻¹⁻¹ = S.calR :=
    Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hR)
  rw [Matrix.add_mul_mul_inv_eq_sub _ _ _ _ S.calQ_posDef.inv.isUnit S.calR_posDef.inv.isUnit
    (by rw [hQi, hRi]; exact S.hess_posDef.isUnit), hQi, hRi]

lemma dotProduct_mulVec_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    (v : ι → ℝ) (u : κ → ℝ) : v ⬝ᵥ M *ᵥ u = (Mᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- Completion of the square for the cost. -/
lemma cost_eq (x₀ : n → ℝ) (u : Fin (T + 1) × m → ℝ) (w : Fin T × r → ℝ) :
    S.cost x₀ u w = Sum.elim x₀ w ⬝ᵥ S.calO *ᵥ Sum.elim x₀ w +
      (u - S.optInput x₀ w) ⬝ᵥ (S.calR + S.calFᵀ * S.calQ * S.calF) *ᵥ (u - S.optInput x₀ w) := by
  have hQ : S.calQᵀ = S.calQ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using S.calQ_posDef.isHermitian.eq
  set H := S.calR + S.calFᵀ * S.calQ * S.calF with hH
  have hHt : Hᵀ = H := S.hess_posDef.isHermitian.isSymm
  have hHdet := (isUnit_iff_isUnit_det _).mp S.hess_posDef.isUnit
  set g := S.calG *ᵥ Sum.elim x₀ w with hg
  set b := S.calFᵀ *ᵥ (S.calQ *ᵥ g) with hb
  have hopt : S.optInput x₀ w = -(H⁻¹ *ᵥ b) := rfl
  have hHb : H *ᵥ (H⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHdet, Matrix.one_mulVec]
  have hO : Sum.elim x₀ w ⬝ᵥ S.calO *ᵥ Sum.elim x₀ w = g ⬝ᵥ S.calQ *ᵥ g - b ⬝ᵥ H⁻¹ *ᵥ b := by
    rw [calO, woodbury, ← hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hg,
      dotProduct_mulVec_comm, transpose_transpose, ← hg, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp only [← Matrix.mulVec_mulVec]
    rw [dotProduct_mulVec_comm, dotProduct_mulVec_comm, hQ]
  have hu : u ⬝ᵥ H *ᵥ u = u ⬝ᵥ S.calR *ᵥ u + (S.calF *ᵥ u) ⬝ᵥ S.calQ *ᵥ (S.calF *ᵥ u) := by
    rw [hH, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_comm S.calFᵀ, transpose_transpose]
  have hcross : (S.calF *ᵥ u) ⬝ᵥ S.calQ *ᵥ g = u ⬝ᵥ b := by
    rw [hb, dotProduct_mulVec_comm S.calFᵀ, transpose_transpose]
  have hcross' : g ⬝ᵥ S.calQ *ᵥ (S.calF *ᵥ u) = u ⬝ᵥ b := by
    rw [dotProduct_mulVec_comm, hQ, dotProduct_comm, hcross]
  have hub : (H⁻¹ *ᵥ b) ⬝ᵥ H *ᵥ u = u ⬝ᵥ b := by
    rw [dotProduct_mulVec_comm, hHt, hHb, dotProduct_comm]
  rw [cost, signalCost_eq, state_eq, ← hg, hO, hopt, sub_neg_eq_add]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hHb, hu, hcross, hcross', hub]
  rw [dotProduct_comm (H⁻¹ *ᵥ b) b]
  ring

/-- **Optimal non-causal controller** (eqs. (5) and (6)): for every initial state and disturbance,
`𝐮̃*` minimises the cost over all input sequences, with optimal value `δᵀ O δ`. -/
theorem isLeast_cost (x₀ : n → ℝ) (w : Fin T × r → ℝ) :
    S.cost x₀ (S.optInput x₀ w) w = Sum.elim x₀ w ⬝ᵥ S.calO *ᵥ Sum.elim x₀ w ∧
      IsLeast (Set.range fun u ↦ S.cost x₀ u w) (Sum.elim x₀ w ⬝ᵥ S.calO *ᵥ Sum.elim x₀ w) := by
  have h1 : S.cost x₀ (S.optInput x₀ w) w = Sum.elim x₀ w ⬝ᵥ S.calO *ᵥ Sum.elim x₀ w := by
    simp [cost_eq]
  refine ⟨h1, ⟨_, h1⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h := S.hess_posDef.posSemidef.dotProduct_mulVec_nonneg (u - S.optInput x₀ w)
  rw [star_trivial] at h
  change _ ≤ S.cost x₀ u w
  rw [cost_eq]
  linarith

/-- `J*(δ) = δᵀ O δ` (eq. (6)). -/
theorem optCost_eq (x₀ : n → ℝ) (w : Fin T × r → ℝ) :
    S.optCost x₀ w = Sum.elim x₀ w ⬝ᵥ S.calO *ᵥ Sum.elim x₀ w :=
  (S.isLeast_cost x₀ w).2.csInf_eq

omit [DecidableEq m] in
/-- The dynamic regret `J(x₀, 𝐮, 𝐰) - J*(x₀, 𝐰)` incurred by the controller `𝐮 = 𝒦𝐱`. -/
@[expose] noncomputable def regret (K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ) (x₀ : n → ℝ)
    (w : Fin T × r → ℝ) : ℝ :=
  S.cost x₀ (K *ᵥ (S.stateResponse K *ᵥ Sum.elim x₀ w)) w - S.optCost x₀ w

/-- The matrix `Φᵀ C Φ - O` of the regret. -/
@[expose] noncomputable def gap
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) :
    Matrix (n ⊕ Fin T × r) (n ⊕ Fin T × r) ℝ :=
  Φᵀ * S.calC * Φ - S.calO

lemma dotProduct_gap (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ)
    (δ : n ⊕ Fin T × r → ℝ) :
    δ ⬝ᵥ S.gap Φ *ᵥ δ = (Φ *ᵥ δ) ⬝ᵥ S.calC *ᵥ (Φ *ᵥ δ) - δ ⬝ᵥ S.calO *ᵥ δ := by
  rw [gap, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_comm Φᵀ, transpose_transpose]

omit [DecidableEq m] in
/-- The trajectory generated by the inputs `Φ_u δ` is `Φ_x δ`. -/
lemma IsSystemResponse.state_eq
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.slpMatrix * Φ = S.calE) (x₀ : n → ℝ) (w : Fin T × r → ℝ) :
    S.state x₀ (Φ.toRows₂ *ᵥ Sum.elim x₀ w) w = Φ.toRows₁ *ᵥ Sum.elim x₀ w := by
  symm
  refine IsTrajectory.eq_state S ((S.isTrajectory_iff _ _ _ _).mpr ?_)
  have h := congrArg (· *ᵥ Sum.elim x₀ w) hΦ
  rw [← fromRows_toRows Φ, slpMatrix, fromCols_mul_fromRows] at h
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec] at h
  rw [← h]
  abel

/-- Any `Φ` satisfying the constraint (9) has cost-to-benchmark gap `δᵀ(Φᵀ C Φ - O)δ`. -/
lemma cost_sub_optCost_eq
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.slpMatrix * Φ = S.calE) (x₀ : n → ℝ) (w : Fin T × r → ℝ) :
    S.cost x₀ (Φ.toRows₂ *ᵥ Sum.elim x₀ w) w - S.optCost x₀ w =
      Sum.elim x₀ w ⬝ᵥ S.gap Φ *ᵥ Sum.elim x₀ w := by
  rw [dotProduct_gap, optCost_eq, cost, IsSystemResponse.state_eq S hΦ, signalCost_eq_calC]
  congr 2 <;> · rw [← fromRows_mulVec, fromRows_toRows]

/-- **The regret as a quadratic form** (eq. (10)): the regret of the causal controller `𝒦` with
system response `Φ` is `δᵀ(Φᵀ C Φ - O)δ`. -/
theorem regret_eq {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ}
    (hK : K.IsBlockLowerTriangular) (x₀ : n → ℝ) (w : Fin T × r → ℝ) :
    S.regret K x₀ w = Sum.elim x₀ w ⬝ᵥ S.gap (S.response K) *ᵥ Sum.elim x₀ w := by
  rw [← S.cost_sub_optCost_eq (S.isSystemResponse_response hK).2, regret, response,
    toRows₂_fromRows, Matrix.mulVec_mulVec]

omit [Fintype r] in
lemma calO_isHermitian : S.calO.IsHermitian := by
  have h : (S.calQ⁻¹ + S.calF * S.calR⁻¹ * S.calFᵀ)⁻¹.IsHermitian := by
    have := (S.calR_posDef.inv.posSemidef.mul_mul_conjTranspose_same S.calF).isHermitian
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact (S.calQ_posDef.inv.isHermitian.add this).inv
  have := isHermitian_conjTranspose_mul_mul S.calG h
  rwa [conjTranspose_eq_transpose_of_trivial] at this

omit [Fintype r] in
lemma gap_isHermitian (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) :
    (S.gap Φ).IsHermitian := by
  have := isHermitian_conjTranspose_mul_mul Φ S.calC_posDef.isHermitian
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact this.sub S.calO_isHermitian

omit [Fintype r] in
/-- `Φᵀ C Φ - O ⪰ 0` for every `Φ` satisfying the constraint (9), because no input sequence beats
the optimal non-causal one. -/
theorem gap_posSemidef [Finite r]
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.slpMatrix * Φ = S.calE) : (S.gap Φ).PosSemidef := by
  cases nonempty_fintype r
  refine PosSemidef.of_dotProduct_mulVec_nonneg (S.gap_isHermitian Φ) fun δ ↦ ?_
  obtain ⟨x₀, w, rfl⟩ : ∃ x₀ w, δ = Sum.elim x₀ w := ⟨δ ∘ Sum.inl, δ ∘ Sum.inr, by simp⟩
  rw [star_trivial, ← S.cost_sub_optCost_eq hΦ, sub_nonneg, optCost_eq]
  exact (S.isLeast_cost x₀ w).2.2 ⟨_, rfl⟩

end LTVSystem

end Papers.arxiv_2202_13763
