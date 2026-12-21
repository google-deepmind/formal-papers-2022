/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2202_13763.LMI
public import Papers.arxiv_2202_13763.Spectral

import Mathlib.Algebra.Order.Star.Real

/-!
# Regret optimal control with bounded disturbance energy

Theorem 1 and Corollary 1 of `arXiv:2202.13763v2`, together with the tightness statements and the
remarks on the initial state which follow them.

## Main declarations

* `LTVSystem.optRegret`: the optimal dynamic regret `Regret*` (eq. (3)).
* `LTVSystem.IsFeasible`, `LTVSystem.sdpValues`: the SDP (12).
* `LTVSystem.exists_isLeast_sdpValues`: the SDP attains its minimum.
* `LTVSystem.optRegret_eq_sdp`: Theorem 1.
* `LTVSystem.regret_le_sigmaMax`: Corollary 1, with its tightness.
* `LTVSystem.sigmaMin_le_sdp_div_le_sigmaMax`: the sandwich of `γ*` after Corollary 1.
* `LTVSystem.regret_le_of_initial_zero`: the case `x₀ = 0`.
* `LTVSystem.epigraph_iff`: the LMI of the epigraph form of (17).
-/

public section

open Matrix

namespace Papers.arxiv_2202_13763

namespace LTVSystem

variable {T : ℕ} {n m r : Type*} [Fintype n] [Fintype m] [Fintype r] [DecidableEq n]
variable (S : LTVSystem T n m r)

/-- The worst-case regret `max_{‖𝐰‖² = ω} (J(x₀, 𝒦𝐱, 𝐰) - J*(x₀, 𝐰))` of the controller `𝒦`. -/
@[expose] noncomputable def worstRegret (K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ)
    (x₀ : n → ℝ) (ω : ℝ) : ℝ :=
  sSup (S.regret K x₀ '' {w | w ⬝ᵥ w = ω})

/-- The optimal dynamic regret `Regret*` (eq. (3)), minimised over the causal controllers `𝐮 = 𝒦𝐱`
of eq. (7). -/
@[expose] noncomputable def optRegret (x₀ : n → ℝ) (ω : ℝ) : ℝ :=
  sInf ((fun K ↦ S.worstRegret K x₀ ω) ''
    {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ | K.IsBlockLowerTriangular})

variable [DecidableEq m]

/-- The regret form `δᵀ(Φᵀ C Φ - O)δ` at `δ = [x₀; 𝐰]`. -/
@[expose] noncomputable def form
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) (x₀ : n → ℝ)
    (w : Fin T × r → ℝ) : ℝ :=
  Sum.elim x₀ w ⬝ᵥ S.gap Φ *ᵥ Sum.elim x₀ w

/-- Feasibility of `(Φ, γ, λ)` for the SDP (12). -/
@[expose] def IsFeasible [DecidableEq r] (x₀ : n → ℝ) (ω : ℝ)
    (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ) (γ l : ℝ) : Prop :=
  0 ≤ l ∧ S.IsSystemResponse Φ ∧
    (S.lmi x₀ Φ (-(l * ω) + γ) (l • (1 : Matrix (Fin T × r) (Fin T × r) ℝ))).PosSemidef

/-- The objective values of the SDP (12). -/
@[expose] def sdpValues [DecidableEq r] (x₀ : n → ℝ) (ω : ℝ) : Set ℝ :=
  {γ | ∃ Φ l, S.IsFeasible x₀ ω Φ γ l}

/-! ### The worst-case disturbance -/

lemma form_nonneg {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.slpMatrix * Φ = S.calE) (x₀ : n → ℝ) (w : Fin T × r → ℝ) : 0 ≤ S.form Φ x₀ w := by
  simpa [form] using (S.gap_posSemidef hΦ).dotProduct_mulVec_nonneg (Sum.elim x₀ w)

lemma continuous_form (Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ)
    (x₀ : n → ℝ) : Continuous (S.form Φ x₀) := by
  change Continuous fun w ↦ Sum.elim x₀ w ⬝ᵥ S.gap Φ *ᵥ Sum.elim x₀ w
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  fun_prop

/-- **Relaxation of the energy constraint**: every disturbance in the ball `‖𝐰‖² ≤ ω` is dominated
by one on the sphere `‖𝐰‖² = ω`, because the regret form is convex. -/
lemma exists_sphere_ge (hT : 0 < T) [Nonempty r]
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.slpMatrix * Φ = S.calE) (x₀ : n → ℝ) {ω : ℝ} {w : Fin T × r → ℝ} (hw : w ⬝ᵥ w ≤ ω) :
    ∃ w', w' ⬝ᵥ w' = ω ∧ S.form Φ x₀ w ≤ S.form Φ x₀ w' := by
  classical
  let q : Fin T × r := (⟨0, hT⟩, Classical.arbitrary r)
  set d : Fin T × r → ℝ := Pi.single q 1 with hd
  have hdd : d ⬝ᵥ d = 1 := by simp [hd]
  have hG := S.gap_posSemidef hΦ
  have hsymm : (S.gap Φ)ᵀ = S.gap Φ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  set e : n ⊕ Fin T × r → ℝ := Sum.elim 0 d
  set b := e ⬝ᵥ S.gap Φ *ᵥ Sum.elim x₀ w
  have hnn : 0 ≤ e ⬝ᵥ S.gap Φ *ᵥ e := by simpa using hG.dotProduct_mulVec_nonneg e
  have hcross : Sum.elim x₀ w ⬝ᵥ S.gap Φ *ᵥ e = b := by
    rw [dotProduct_mulVec_comm, hsymm, dotProduct_comm]
  have hline : ∀ s : ℝ, S.form Φ x₀ (w + s • d) =
      S.form Φ x₀ w + 2 * s * b + s ^ 2 * (e ⬝ᵥ S.gap Φ *ᵥ e) := fun s ↦ by
    have h : Sum.elim x₀ (w + s • d) = Sum.elim x₀ w + s • e := by
      ext (i | i) <;> simp [e]
    simp only [form, h, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
    ring
  set p := w ⬝ᵥ d
  set R := √(p ^ 2 + (ω - w ⬝ᵥ w)) with hR
  have hR2 : R ^ 2 = p ^ 2 + (ω - w ⬝ᵥ w) := Real.sq_sqrt (by nlinarith [sq_nonneg p])
  have hRp : |p| ≤ R := Real.abs_le_sqrt (by linarith)
  have hnorm : ∀ s : ℝ, (w + s • d) ⬝ᵥ (w + s • d) = w ⬝ᵥ w + 2 * s * p + s ^ 2 := fun s ↦ by
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hdd,
      dotProduct_comm d w]
    ring
  rcases le_total 0 b with hb | hb
  · refine ⟨w + (-p + R) • d, by rw [hnorm]; nlinarith, ?_⟩
    have hs : 0 ≤ -p + R := by linarith [le_abs_self p]
    rw [hline]
    nlinarith [mul_nonneg hs hb, mul_nonneg (sq_nonneg (-p + R)) hnn]
  · refine ⟨w + (-p - R) • d, by rw [hnorm]; nlinarith, ?_⟩
    have hs : -p - R ≤ 0 := by linarith [neg_abs_le p]
    rw [hline]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hs hb, mul_nonneg (sq_nonneg (-p - R)) hnn]

private lemma isCompact_ball (ω : ℝ) : IsCompact {w : Fin T × r → ℝ | w ⬝ᵥ w ≤ ω} := by
  have hcont : Continuous fun w : Fin T × r → ℝ ↦ w ⬝ᵥ w := by
    simp only [dotProduct]
    fun_prop
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := -√ω) (b := √ω)).of_isClosed_subset
    (isClosed_le hcont continuous_const) fun w hw i _ ↦ abs_le.mp (Real.abs_le_sqrt ?_)
  have h : w i * w i ≤ w ⬝ᵥ w :=
    Finset.single_le_sum (f := fun j ↦ w j * w j) (fun j _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [sq]
  exact h.trans hw

/-- The worst-case regret form over `‖𝐰‖² = ω` is attained, and it is also the worst case over
`‖𝐰‖² ≤ ω`. -/
lemma exists_worst (hT : 0 < T) [Nonempty r]
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.slpMatrix * Φ = S.calE) (x₀ : n → ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    ∃ w, w ⬝ᵥ w = ω ∧ ∀ w', w' ⬝ᵥ w' ≤ ω → S.form Φ x₀ w' ≤ S.form Φ x₀ w := by
  obtain ⟨w₁, hw₁, hmax⟩ := (isCompact_ball ω).exists_isMaxOn ⟨0, by simpa using hω⟩
    (S.continuous_form Φ x₀).continuousOn
  obtain ⟨w, hw, hle⟩ := S.exists_sphere_ge hT hΦ x₀ hw₁
  exact ⟨w, hw, fun w' hw' ↦ (hmax hw').trans hle⟩

/-! ### Theorem 1 -/

variable [DecidableEq r]

/-- For a system response `Φ`, the SDP constraints can be met with the value `γ` exactly when the
regret form is at most `γ` for all disturbances with `‖𝐰‖² ≤ ω`. -/
theorem exists_isFeasible_iff {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.IsSystemResponse Φ) (x₀ : n → ℝ) {ω : ℝ} (hω : 0 < ω) (γ : ℝ) :
    (∃ l, S.IsFeasible x₀ ω Φ γ l) ↔ ∀ w, w ⬝ᵥ w ≤ ω → S.form Φ x₀ w ≤ γ := by
  have hM : ∀ l : ℝ, (l • (1 : Matrix (Fin T × r) (Fin T × r) ℝ)).IsSymm := fun l ↦
    isSymm_one.smul l
  simp only [form]
  rw [S.exists_multiplier_iff x₀ hω Φ γ]
  refine exists_congr fun l ↦ ?_
  rw [IsFeasible, S.lmi_posSemidef_iff x₀ Φ _ (hM l)]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hΦ, h.2⟩⟩

omit [Fintype r] in
/-- **The SDP (12) attains its minimum.** -/
theorem exists_isLeast_sdpValues [Finite r] (x₀ : n → ℝ) {ω : ℝ} (hω : 0 < ω) :
    ∃ γ, IsLeast (S.sdpValues x₀ ω) γ := by
  cases nonempty_fintype r
  let F : Set (Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ ×
      (Fin 2 → ℝ)) := {p | 0 ≤ p.2 1 ∧ ∀ (t : ℝ) (w : Fin T × r → ℝ),
        S.pencilForm x₀ p.1 t w ≤ (-(p.2 1 * ω) + p.2 0) * t ^ 2 + p.2 1 * (w ⬝ᵥ w)}
  have hF : IsClosed F := by
    have h1 : IsClosed {p : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ ×
        (Fin 2 → ℝ) | 0 ≤ p.2 1} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {p : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (Unit ⊕ Fin T × r) ℝ ×
        (Fin 2 → ℝ) | ∀ (t : ℝ) (w : Fin T × r → ℝ),
          S.pencilForm x₀ p.1 t w ≤ (-(p.2 1 * ω) + p.2 0) * t ^ 2 + p.2 1 * (w ⬝ᵥ w)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t ↦ isClosed_iInter fun w ↦
        isClosed_le ((S.continuous_pencilForm x₀ t w).comp continuous_fst) (by fun_prop)
    exact h1.inter h2
  have hiff : ∀ Φ (l : Fin 2 → ℝ), S.IsSystemResponse Φ →
      ((pencil x₀ Φ, l) ∈ F ↔ S.IsFeasible x₀ ω Φ (l 0) (l 1)) := fun Φ l hΦ ↦ by
    rw [IsFeasible, S.lmi_posSemidef_iff x₀ Φ _ (isSymm_one.smul (l 1))]
    simp only [F, Set.mem_ofPred_eq, pencilForm_pencil, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    exact ⟨fun h ↦ ⟨h.1, hΦ, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hne : ∃ Φ l, S.IsSystemResponse Φ ∧ (pencil x₀ Φ, l) ∈ F := by
    obtain ⟨Φ, hΦ⟩ := S.exists_isSystemResponse
    obtain ⟨w, -, hmax⟩ := (isCompact_ball ω).exists_isMaxOn ⟨0, by simpa using hω.le⟩
      (S.continuous_form Φ x₀).continuousOn
    obtain ⟨l, hl⟩ := (S.exists_isFeasible_iff hΦ x₀ hω _).mpr fun w' hw' ↦ hmax hw'
    exact ⟨Φ, ![S.form Φ x₀ w, l], hΦ, (hiff _ _ hΦ).mpr (by simpa using hl)⟩
  have hbd : ∀ b : ℝ, ∃ c : ℝ, ∀ Φ (l : Fin 2 → ℝ), S.IsSystemResponse Φ → (pencil x₀ Φ, l) ∈ F →
      l 0 ≤ b → (∀ i, |l i| ≤ c) ∧ ∀ w : Fin T × r → ℝ, w ⬝ᵥ w ≤ ω →
        Sum.elim x₀ w ⬝ᵥ S.gap Φ *ᵥ Sum.elim x₀ w ≤ b := by
    intro b
    refine ⟨max b (b / ω), fun Φ l hΦ hl hb ↦ ?_⟩
    have hform := (S.exists_isFeasible_iff hΦ x₀ hω _).mp ⟨_, (hiff _ _ hΦ).mp hl⟩
    have h0 := hl.2 1 0
    change S.pencilForm x₀ (pencil x₀ Φ) 1 0 ≤ _ at h0
    rw [pencilForm_pencil, one_smul] at h0
    have hnn := S.form_nonneg hΦ.2 x₀ 0
    rw [form] at hnn
    simp only [one_pow, mul_one, dotProduct_zero, mul_zero, add_zero] at h0
    have hl1 : 0 ≤ l 1 := hl.1
    have hl1ω : 0 ≤ l 1 * ω := mul_nonneg hl1 hω.le
    refine ⟨fun i ↦ ?_, fun w hw ↦ (hform w hw).trans hb⟩
    fin_cases i
    · change |l 0| ≤ _
      rw [abs_of_nonneg (by linarith)]
      exact hb.trans (le_max_left _ _)
    · change |l 1| ≤ _
      rw [abs_of_nonneg hl1]
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hω]
      linarith
  obtain ⟨v, hv⟩ := S.exists_isLeast_response x₀ hω hF (obj := fun l ↦ l 0) (by fun_prop) hne hbd
  refine ⟨v, ?_⟩
  convert hv using 1
  ext γ
  constructor
  · rintro ⟨Φ, l, h⟩
    exact ⟨Φ, ![γ, l], h.2.1, (hiff _ _ h.2.1).mpr (by simpa using h), by simp⟩
  · rintro ⟨Φ, l, hΦ, hl, rfl⟩
    exact ⟨Φ, l 1, (hiff _ _ hΦ).mp hl⟩

/-- **Theorem 1.**  Let `ω > 0`, let the disturbance space be nontrivial and let `ℰ` have a left
inverse (for square `E_k`, as used for `Φ_x⁻¹` in the paper, this says that every `E_k` is
invertible).  Then the SDP (12) has a minimum `γ*`, and:

* `γ*` is the optimal dynamic regret `Regret*`, which is attained by a causal controller;
* for every optimal solution `Φ*` of (12), `Φ_x*` has a left inverse `L` (the inverse `Φ_x*⁻¹` in
  the square case) such that `𝒦* = Φ_u* L` is causal and has the system response `Φ*`;
* this controller incurs at most the regret `γ*` for all disturbances with `‖𝐰‖² ≤ ω` (eq. (13)),
  and exactly `γ*` for some disturbance with `‖𝐰‖² = ω` (eq. (15)). -/
theorem optRegret_eq_sdp (hT : 0 < T) [Nonempty r]
    (hE : ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ, L * S.calE = 1) (x₀ : n → ℝ) {ω : ℝ}
    (hω : 0 < ω) :
    ∃ γ, IsLeast (S.sdpValues x₀ ω) γ ∧ S.optRegret x₀ ω = γ ∧
      IsLeast ((fun K ↦ S.worstRegret K x₀ ω) ''
        {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ | K.IsBlockLowerTriangular}) γ ∧
      ∀ Φ l, S.IsFeasible x₀ ω Φ γ l →
        ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ,
          L * Φ.toRows₁ = 1 ∧ (Fintype.card r = Fintype.card n → Φ.toRows₁ * L = 1) ∧
          (Φ.toRows₂ * L).IsBlockLowerTriangular ∧ S.response (Φ.toRows₂ * L) = Φ ∧
          (∀ w, w ⬝ᵥ w ≤ ω → S.regret (Φ.toRows₂ * L) x₀ w ≤ γ) ∧
          ∃ w, w ⬝ᵥ w = ω ∧ S.regret (Φ.toRows₂ * L) x₀ w = γ := by
  obtain ⟨γ, hγ⟩ := S.exists_isLeast_sdpValues x₀ hω
  -- the worst-case regret of a causal controller is attained and is feasible for the SDP
  have hworst : ∀ K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ, K.IsBlockLowerTriangular →
      ∃ w, w ⬝ᵥ w = ω ∧ S.worstRegret K x₀ ω = S.regret K x₀ w ∧
        (∀ w', w' ⬝ᵥ w' ≤ ω → S.regret K x₀ w' ≤ S.regret K x₀ w) ∧ γ ≤ S.regret K x₀ w := by
    intro K hK
    have hΦ := S.isSystemResponse_response hK
    have hreg : ∀ w, S.regret K x₀ w = S.form (S.response K) x₀ w := S.regret_eq hK x₀
    obtain ⟨w, hw, hmax⟩ := S.exists_worst hT hΦ.2 x₀ hω.le
    refine ⟨w, hw, ?_, fun w' hw' ↦ by rw [hreg, hreg]; exact hmax w' hw', ?_⟩
    · refine IsGreatest.csSup_eq ⟨⟨w, hw, rfl⟩, ?_⟩
      rintro _ ⟨w', hw', rfl⟩
      rw [hreg, hreg]
      exact hmax w' (le_of_eq hw')
    · rw [hreg]
      obtain ⟨l, hl⟩ := (S.exists_isFeasible_iff hΦ x₀ hω _).mpr hmax
      exact hγ.2 ⟨_, l, hl⟩
  -- the controller recovered from an optimal solution
  have hrec : ∀ Φ l, S.IsFeasible x₀ ω Φ γ l →
      ∃ L : Matrix (n ⊕ Fin T × r) (Fin (T + 1) × n) ℝ,
        L * Φ.toRows₁ = 1 ∧ (Fintype.card r = Fintype.card n → Φ.toRows₁ * L = 1) ∧
        (Φ.toRows₂ * L).IsBlockLowerTriangular ∧ S.response (Φ.toRows₂ * L) = Φ ∧
        (∀ w, w ⬝ᵥ w ≤ ω → S.regret (Φ.toRows₂ * L) x₀ w ≤ γ) ∧
        ∃ w, w ⬝ᵥ w = ω ∧ S.regret (Φ.toRows₂ * L) x₀ w = γ := by
    intro Φ l h
    obtain ⟨L, h1, h2, h3, h4⟩ := S.exists_controller hE h.2.1
    have hle : ∀ w, w ⬝ᵥ w ≤ ω → S.regret (Φ.toRows₂ * L) x₀ w ≤ γ := fun w hw ↦ by
      rw [S.regret_eq h3, h4]
      exact (S.exists_isFeasible_iff h.2.1 x₀ hω γ).mp ⟨l, h⟩ w hw
    obtain ⟨w, hw, -, -, hge⟩ := hworst _ h3
    exact ⟨L, h1, h2, h3, h4, hle, w, hw, (hle w hw.le).antisymm hge⟩
  have hleast : IsLeast ((fun K ↦ S.worstRegret K x₀ ω) ''
      {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ | K.IsBlockLowerTriangular}) γ := by
    constructor
    · obtain ⟨Φ, l, h⟩ := hγ.1
      obtain ⟨L, -, -, h3, -, hle, -⟩ := hrec Φ l h
      refine ⟨Φ.toRows₂ * L, h3, ?_⟩
      obtain ⟨w, hw, hsup, -, hge⟩ := hworst _ h3
      change S.worstRegret _ x₀ ω = γ
      rw [hsup]
      exact (hle w hw.le).antisymm hge
    · rintro _ ⟨K, hK, rfl⟩
      obtain ⟨w, -, hsup, -, hge⟩ := hworst K hK
      change γ ≤ S.worstRegret K x₀ ω
      rwa [hsup]
  exact ⟨γ, hγ, hleast.csInf_eq, hleast, hrec⟩

/-! ### Corollary 1 and the remarks on the initial state -/

/-- **Corollary 1**, with its tightness: the regret of a causal controller with system response `Φ`,
in particular of the controller recovered from an optimal solution of (12), is at most
`σ_max(Φᵀ C Φ - O) (‖x₀‖² + ‖𝐰‖²)` for *every* initial state and disturbance, and equality holds
for some `(x₀, 𝐰)` with `‖x₀‖² + ‖𝐰‖² = 1`. -/
theorem regret_le_sigmaMax {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    (∀ x₀ w, S.regret K x₀ w ≤ sigmaMax (S.gap (S.response K)) * (x₀ ⬝ᵥ x₀ + w ⬝ᵥ w)) ∧
      (Nonempty (n ⊕ Fin T × r) → ∃ x₀ w, x₀ ⬝ᵥ x₀ + w ⬝ᵥ w = 1 ∧
        S.regret K x₀ w = sigmaMax (S.gap (S.response K)) * (x₀ ⬝ᵥ x₀ + w ⬝ᵥ w)) := by
  have hG := S.gap_posSemidef (S.isSystemResponse_response hK).2
  constructor
  · intro x₀ w
    rw [S.regret_eq hK, ← sumElim_dotProduct_sumElim]
    exact dotProduct_mulVec_le_sigmaMax hG _
  · intro _
    obtain ⟨δ, h1, h2⟩ := exists_dotProduct_mulVec_eq_sigmaMax hG
    obtain ⟨x₀, w, rfl⟩ : ∃ x₀ w, δ = Sum.elim x₀ w := ⟨δ ∘ Sum.inl, δ ∘ Sum.inr, by simp⟩
    rw [sumElim_dotProduct_sumElim] at h1
    exact ⟨x₀, w, h1, by rw [S.regret_eq hK, h2, h1, mul_one]⟩

/-- The sandwich after Corollary 1: for an optimal solution `Φ*` of (12) with value `γ*`,
`σ_min(Φ*ᵀ C Φ* - O) ≤ γ* / (ω + ‖x₀‖²) ≤ σ_max(Φ*ᵀ C Φ* - O)`. -/
theorem sigmaMin_le_sdp_div_le_sigmaMax (hT : 0 < T) [Nonempty r] (x₀ : n → ℝ) {ω : ℝ}
    (hω : 0 < ω) {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ} {γ l : ℝ}
    (hγ : IsLeast (S.sdpValues x₀ ω) γ) (h : S.IsFeasible x₀ ω Φ γ l) :
    sigmaMin (S.gap Φ) ≤ γ / (ω + x₀ ⬝ᵥ x₀) ∧ γ / (ω + x₀ ⬝ᵥ x₀) ≤ sigmaMax (S.gap Φ) := by
  have hG := S.gap_posSemidef h.2.1.2
  obtain ⟨w, hw, hmax⟩ := S.exists_worst hT h.2.1.2 x₀ hω.le
  have hγw : γ = S.form Φ x₀ w := by
    refine le_antisymm ?_ ((S.exists_isFeasible_iff h.2.1 x₀ hω γ).mp ⟨l, h⟩ w hw.le)
    obtain ⟨l', hl'⟩ := (S.exists_isFeasible_iff h.2.1 x₀ hω _).mpr hmax
    exact hγ.2 ⟨Φ, l', hl'⟩
  have hx : 0 ≤ x₀ ⬝ᵥ x₀ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hpos : 0 < ω + x₀ ⬝ᵥ x₀ := by linarith
  have hδ : Sum.elim x₀ w ⬝ᵥ Sum.elim x₀ w = ω + x₀ ⬝ᵥ x₀ := by
    rw [sumElim_dotProduct_sumElim, hw, add_comm]
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos, hγw, ← hδ]
  exact ⟨sigmaMin_mul_le_dotProduct_mulVec hG _, dotProduct_mulVec_le_sigmaMax hG _⟩

/-- The case `x₀ = 0`: the controller recovered from a solution of (12) of value `γ` satisfies
`Regret ≤ (γ / ω) ‖𝐰‖²` for every disturbance.  The paper prints `Regret ≤ γ* ‖𝐰‖²`, which is this
bound for `ω = 1`. -/
theorem regret_le_of_initial_zero {ω : ℝ} (hω : 0 < ω)
    {K : Matrix (Fin (T + 1) × m) (Fin (T + 1) × n) ℝ} (hK : K.IsBlockLowerTriangular) {γ l : ℝ}
    (h : S.IsFeasible 0 ω (S.response K) γ l) (w : Fin T × r → ℝ) :
    S.regret K 0 w ≤ γ / ω * (w ⬝ᵥ w) := by
  have hle := (S.exists_isFeasible_iff h.2.1 0 hω γ).mp ⟨l, h⟩
  rw [S.regret_eq hK]
  change S.form (S.response K) 0 w ≤ _
  have hscale : ∀ s : ℝ, S.form (S.response K) 0 (s • w) = s ^ 2 * S.form (S.response K) 0 w :=
    fun s ↦ by
      have hs : Sum.elim (0 : n → ℝ) (s • w) = s • Sum.elim (0 : n → ℝ) w := by
        ext (i | i) <;> simp
      simp only [form, hs, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
  have hwnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  rcases eq_or_lt_of_le hwnn with hw | hw
  · have hw0 : w = 0 := dotProduct_self_eq_zero.mp hw.symm
    have h0 := hscale 0
    rw [zero_smul, sq, zero_mul, zero_mul] at h0
    rw [hw0, h0, dotProduct_zero, mul_zero]
  · have hs := Real.sq_sqrt (div_nonneg hω.le hw.le)
    have h1 := hle (√(ω / (w ⬝ᵥ w)) • w) (by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hs,
        div_mul_cancel₀ _ hw.ne'])
    rw [hscale, hs] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hω]
    rw [div_mul_eq_mul_div, div_le_iff₀ hw] at h1
    linarith

/-- The epigraph form of (17): for a system response `Φ`, `σ_max(Φᵀ C Φ - O) ≤ γ` if and only if
`Φᵀ C Φ - O ⪯ γ 𝕀`, if and only if the linear matrix inequality `[O + γ𝕀, Φᵀ; Φ, C⁻¹] ⪰ 0` holds.
The paper prints the norm *squared* in this equivalence. -/
theorem epigraph_iff [Nonempty (n ⊕ Fin T × r)]
    {Φ : Matrix ((Fin (T + 1) × n) ⊕ (Fin (T + 1) × m)) (n ⊕ Fin T × r) ℝ}
    (hΦ : S.IsSystemResponse Φ) (γ : ℝ) :
    (sigmaMax (S.gap Φ) ≤ γ ↔ (γ • (1 : Matrix _ _ ℝ) - S.gap Φ).PosSemidef) ∧
      (sigmaMax (S.gap Φ) ≤ γ ↔
        (fromBlocks (S.calO + γ • (1 : Matrix _ _ ℝ)) Φᵀ Φ S.calC⁻¹).PosSemidef) := by
  have hG := S.gap_posSemidef hΦ.2
  have h1 : sigmaMax (S.gap Φ) ≤ γ ↔ (γ • (1 : Matrix _ _ ℝ) - S.gap Φ).PosSemidef := by
    have hherm : (γ • (1 : Matrix _ _ ℝ) - S.gap Φ).IsHermitian :=
      (isHermitian_iff_isSymm.mpr (isSymm_one.smul γ)).sub hG.isHermitian
    have hval : ∀ δ : n ⊕ Fin T × r → ℝ, δ ⬝ᵥ (γ • (1 : Matrix _ _ ℝ) - S.gap Φ) *ᵥ δ =
        γ * (δ ⬝ᵥ δ) - δ ⬝ᵥ S.gap Φ *ᵥ δ := fun δ ↦ by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    constructor
    · intro h
      refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun δ ↦ ?_
      rw [star_trivial, hval, sub_nonneg]
      exact (dotProduct_mulVec_le_sigmaMax hG δ).trans (mul_le_mul_of_nonneg_right h
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))
    · intro h
      obtain ⟨δ, hδ, hmax⟩ := exists_dotProduct_mulVec_eq_sigmaMax hG
      have := h.dotProduct_mulVec_nonneg δ
      rw [star_trivial, hval, hδ, hmax] at this
      linarith
  refine ⟨h1, h1.trans ?_⟩
  have hCi : S.calC⁻¹.PosDef := S.calC_posDef.inv
  let _ : Invertible S.calC⁻¹ := hCi.isUnit.invertible
  have hCC : S.calC⁻¹⁻¹ = S.calC :=
    Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp S.calC_posDef.isUnit)
  have h := PosDef.fromBlocks₂₂ (S.calO + γ • (1 : Matrix _ _ ℝ)) Φᵀ hCi
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hCC] at h
  rw [h, gap]
  congr! 1
  abel

end LTVSystem

end Papers.arxiv_2202_13763
