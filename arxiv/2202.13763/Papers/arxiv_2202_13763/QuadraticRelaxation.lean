/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Analysis.Matrix.Order
import PaperLib.Analysis.Matrix.SimultaneousSymmDiag
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.LinearAlgebra.Matrix.PosDefScaling
import PaperLib.Optimization.Conic.EllitopeRelaxation
import PaperLib.Optimization.Conic.HyperplaneRounding
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The `2/π` bound for quadratic programs with commuting quadratic constraints

Lemma 1 of `arXiv:2202.13763v2` (Ye 1999, Theorem 2; Ben-Tal and Nemirovski 2001,
Proposition 4.10.5).  The paper cites the result; here it is proved by Gaussian sign rounding of an
optimal solution of the semidefinite relaxation.

## Main declarations

* `qcqpValues`, `qcqpDualValues`: the values of the quadratic program and of its dual SDP.
* `exists_sign_rounding`: for `W ⪰ 0` and `D ⪰ 0` there is `y` with `y_i² = W_{ii}` and
  `(2/π) ⟨D, W⟩ ≤ yᵀ D y`.
* `two_div_pi_mul_dual_le`: Lemma 1.
-/

public section

open Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2202_13763

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The objective values of `max_x xᵀ D₀ x` subject to `xᵀ D_i x ≤ c_i` for all `i`. -/
@[expose] def qcqpValues (D₀ : Matrix ι ι ℝ) (D : κ → Matrix ι ι ℝ) (c : κ → ℝ) : Set ℝ :=
  {v | ∃ x : ι → ℝ, (∀ i, x ⬝ᵥ D i *ᵥ x ≤ c i) ∧ v = x ⬝ᵥ D₀ *ᵥ x}

/-- The objective values of the dual SDP `min_λ ∑ᵢ c_i λ_i` subject to `λ ≥ 0` and
`∑ᵢ λ_i D_i ⪰ D₀`. -/
@[expose] def qcqpDualValues (D₀ : Matrix ι ι ℝ) (D : κ → Matrix ι ι ℝ) (c : κ → ℝ) : Set ℝ :=
  {v | ∃ l : κ → ℝ, (∀ i, 0 ≤ l i) ∧ (∑ i, l i • D i - D₀).PosSemidef ∧ v = ∑ i, c i * l i}

/-! ### Gaussian sign rounding -/

section Rounding

open Optimization

private lemma measurable_dot (u : κ → ℝ) : Measurable fun r : κ → ℝ ↦ u ⬝ᵥ r := by
  simp only [dotProduct]
  fun_prop

private lemma measurable_sign : Measurable hyperplaneSign := by
  have h : hyperplaneSign = fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else -1 :=
    funext hyperplaneSign_def
  rw [h]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

private lemma exists_unit_smul (u : κ → ℝ) (hu : u ≠ 0) :
    ∃ a : ℝ, ∃ e : κ → ℝ, 0 < a ∧ e ⬝ᵥ e = 1 ∧ u = a • e := by
  have hpos : 0 < u ⬝ᵥ u := by
    refine lt_of_le_of_ne ?_ (fun h ↦ hu (dotProduct_self_eq_zero.mp h.symm))
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hs := Real.sqrt_pos.mpr hpos
  refine ⟨√(u ⬝ᵥ u), (√(u ⬝ᵥ u))⁻¹ • u, hs, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

private lemma memLp_dot (u : κ → ℝ) : MemLp (fun r ↦ u ⬝ᵥ r) 2 (stdGaussianPi κ) := by
  by_cases hu : u = 0
  · simp [hu]
  · obtain ⟨a, e, -, he, rfl⟩ := exists_unit_smul u hu
    have h : MemLp id 2 ((stdGaussianPi κ).map fun r ↦ e ⬝ᵥ r) := by
      rw [stdGaussianPi_map_dotProduct he]
      exact memLp_id_gaussianReal 2
    have h' := h.comp_of_map (measurable_dot e).aemeasurable
    simpa [smul_dotProduct] using h'.const_mul a

private lemma integral_dot_mul_dot (u v : κ → ℝ) :
    ∫ r, (u ⬝ᵥ r) * (v ⬝ᵥ r) ∂(stdGaussianPi κ) = u ⬝ᵥ v := by
  -- polarisation of the second moment in one direction
  have hsq : ∀ u : κ → ℝ, ∫ r, (u ⬝ᵥ r) ^ 2 ∂(stdGaussianPi κ) = u ⬝ᵥ u := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · obtain ⟨a, e, -, he, rfl⟩ := exists_unit_smul u hu
      have h1 : ∫ r, (e ⬝ᵥ r) ^ 2 ∂(stdGaussianPi κ) = 1 := by
        have h := integral_map (μ := stdGaussianPi κ) (measurable_dot e).aemeasurable
          (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
        rw [stdGaussianPi_map_dotProduct he] at h
        rw [← h]
        have hv := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral (by fun_prop)] at hv
        simpa using hv
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_pow, integral_const_mul, h1, he]
      ring
  have hint : ∀ u : κ → ℝ, Integrable (fun r ↦ (u ⬝ᵥ r) ^ 2) (stdGaussianPi κ) :=
    fun u ↦ (memLp_dot u).integrable_sq
  have hpol : ∀ r, (u ⬝ᵥ r) * (v ⬝ᵥ r) =
      (1 / 4 : ℝ) * (((u + v) ⬝ᵥ r) ^ 2 - ((u - v) ⬝ᵥ r) ^ 2) := fun r ↦ by
    rw [add_dotProduct, sub_dotProduct]
    ring
  simp_rw [hpol]
  rw [integral_const_mul, integral_sub (hint _) (hint _), hsq, hsq]
  simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_comm v u]
  ring

private lemma integrable_sign_mul_dot (u v : κ → ℝ) :
    Integrable (fun r ↦ hyperplaneSign (u ⬝ᵥ r) * (v ⬝ᵥ r)) (stdGaussianPi κ) := by
  refine ((memLp_dot v).integrable one_le_two).bdd_mul (c := 1)
    (measurable_sign.comp (measurable_dot u)).aestronglyMeasurable ?_
  exact ae_of_all _ fun r ↦ by simp

/-- `𝔼[sign⟨u, r⟩ ⟨v, r⟩] = √(2/π) ⟨u, v⟩` for a unit vector `u` and standard Gaussian `r`. -/
private lemma integral_sign_mul_dot {u : κ → ℝ} (hu : u ⬝ᵥ u = 1) (v : κ → ℝ) :
    ∫ r, hyperplaneSign (u ⬝ᵥ r) * (v ⬝ᵥ r) ∂(stdGaussianPi κ) = √(2 / Real.pi) * (u ⬝ᵥ v) := by
  have hself : ∫ r, hyperplaneSign (u ⬝ᵥ r) * (u ⬝ᵥ r) ∂(stdGaussianPi κ) = √(2 / Real.pi) := by
    have h := integral_map (μ := stdGaussianPi κ) (measurable_dot u).aemeasurable
      (f := fun x : ℝ ↦ |x|) (by fun_prop)
    rw [stdGaussianPi_map_dotProduct hu] at h
    have habs : ∀ t : ℝ, hyperplaneSign t * t = |t| := fun t ↦ by
      rw [hyperplaneSign_def]
      split_ifs with ht
      · rw [abs_of_nonneg ht, one_mul]
      · rw [abs_of_neg (not_le.mp ht), neg_one_mul]
    simp_rw [habs]
    rw [← h]
    have hg := TauCeti.Probability.integral_abs_gaussianReal 1
    simpa using hg
  have horth : ∀ g : κ → ℝ, u ⬝ᵥ g = 0 →
      ∫ r, hyperplaneSign (u ⬝ᵥ r) * (g ⬝ᵥ r) ∂(stdGaussianPi κ) = 0 := by
    intro g hg
    by_cases hg0 : g = 0
    · simp [hg0]
    · obtain ⟨a, e, ha, he, rfl⟩ := exists_unit_smul g hg0
      have hue : u ⬝ᵥ e = 0 := by
        rw [dotProduct_smul, smul_eq_mul] at hg
        exact (mul_eq_zero.mp hg).resolve_left ha.ne'
      have hmap := integral_map (μ := stdGaussianPi κ)
        (φ := fun r ↦ (u ⬝ᵥ r, e ⬝ᵥ r))
        ((measurable_dot u).prodMk (measurable_dot e)).aemeasurable
        (f := fun p : ℝ × ℝ ↦ hyperplaneSign p.1 * p.2)
        ((measurable_sign.comp measurable_fst).mul measurable_snd).aestronglyMeasurable
      rw [stdGaussianPi_map_dotProduct_pair hu he hue,
        integral_prod_mul (fun x : ℝ ↦ hyperplaneSign x) (fun x : ℝ ↦ x),
        integral_id_gaussianReal, mul_zero] at hmap
      simp only [smul_dotProduct, smul_eq_mul]
      simp_rw [← mul_assoc, mul_comm _ a, mul_assoc]
      rw [integral_const_mul, ← hmap, mul_zero]
  have hdec : ∀ r, hyperplaneSign (u ⬝ᵥ r) * (v ⬝ᵥ r) =
      (u ⬝ᵥ v) * (hyperplaneSign (u ⬝ᵥ r) * (u ⬝ᵥ r)) +
        hyperplaneSign (u ⬝ᵥ r) * ((v - (u ⬝ᵥ v) • u) ⬝ᵥ r) := fun r ↦ by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  simp_rw [hdec]
  rw [integral_add ((integrable_sign_mul_dot u u).const_mul _) (integrable_sign_mul_dot _ _),
    integral_const_mul, hself, horth _ (by simp [dotProduct_sub, dotProduct_smul, hu])]
  ring

open scoped MatrixOrder in
private lemma exists_eq_transpose_mul_self {W : Matrix ι ι ℝ}
    (hW : W.PosSemidef) : ∃ V : Matrix ι ι ℝ, W = Vᵀ * V := by
  classical
  refine ⟨CFC.sqrt W, ?_⟩
  have h := (CFC.sqrt_nonneg W).posSemidef.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [h, CFC.sqrt_mul_sqrt_self W hW.nonneg]

/-- **Gaussian sign rounding**: for `D ⪰ 0` and `W ⪰ 0` there is a vector `y` with `y_i² = W_{ii}`
and `(2/π) tr(D W) ≤ yᵀ D y`. -/
theorem exists_sign_rounding {D W : Matrix ι ι ℝ} (hD : D.PosSemidef) (hW : W.PosSemidef) :
    ∃ y : ι → ℝ, (∀ i, y i ^ 2 = W i i) ∧ 2 / Real.pi * (D * W).trace ≤ y ⬝ᵥ D *ᵥ y := by
  classical
  obtain ⟨V, hV⟩ := exists_eq_transpose_mul_self hW
  let v : ι → ι → ℝ := fun i k ↦ V k i
  have hWv : ∀ i j, W i j = v i ⬝ᵥ v j := fun i j ↦ by rw [hV]; rfl
  let y : (ι → ℝ) → ι → ℝ := fun r i ↦ √(W i i) * hyperplaneSign (v i ⬝ᵥ r)
  have hWii : ∀ i, 0 ≤ W i i := fun i ↦ hW.diag_nonneg
  have hysq : ∀ r i, y r i ^ 2 = W i i := fun r i ↦ by
    simp only [y, mul_pow, Real.sq_sqrt (hWii i), hyperplaneSign_sq, mul_one]
  set c := √(2 / Real.pi) with hc
  have hc2 : c * c = 2 / Real.pi := Real.mul_self_sqrt (by positivity)
  -- the three second moments
  have hyy_int : ∀ i j, Integrable (fun r ↦ y r i * y r j) (stdGaussianPi ι) := fun i j ↦ by
    refine Integrable.of_bound (C := √(W i i) * √(W j j)) ?_ (ae_of_all _ fun r ↦ ?_)
    · exact (((measurable_sign.comp (measurable_dot _)).const_mul _).mul
        ((measurable_sign.comp (measurable_dot _)).const_mul _)).aestronglyMeasurable
    · simp [y, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hgg_int : ∀ i j, Integrable (fun r ↦ (v i ⬝ᵥ r) * (v j ⬝ᵥ r)) (stdGaussianPi ι) :=
    fun i j ↦ (memLp_dot (v i)).integrable_mul (memLp_dot (v j))
  have hyg_int : ∀ i j, Integrable (fun r ↦ y r i * (v j ⬝ᵥ r)) (stdGaussianPi ι) := fun i j ↦ by
    simp only [y, mul_assoc]
    exact (integrable_sign_mul_dot (v i) (v j)).const_mul _
  have hyg : ∀ i j, ∫ r, y r i * (v j ⬝ᵥ r) ∂(stdGaussianPi ι) = c * W i j := fun i j ↦ by
    simp only [y, mul_assoc, integral_const_mul]
    by_cases hi : v i = 0
    · simp [hWv, hi]
    · obtain ⟨a, e, ha, he, hve⟩ := exists_unit_smul (v i) hi
      have hsign : ∀ r, hyperplaneSign (v i ⬝ᵥ r) = hyperplaneSign (e ⬝ᵥ r) := fun r ↦ by
        rw [hve, smul_dotProduct, smul_eq_mul, hyperplaneSign_mul_pos ha]
      have hs : √(W i i) = a := by
        rw [hWv, hve, smul_dotProduct, dotProduct_smul, he, smul_eq_mul, smul_eq_mul, mul_one,
          Real.sqrt_mul_self ha.le]
      simp_rw [hsign]
      rw [integral_sign_mul_dot he, hs, hWv, hve, smul_dotProduct, smul_eq_mul]
      ring
  -- compare `y` with the rescaled Gaussian vector
  have hpt : ∀ r, ∑ i, ∑ j, D i j * ((2 * c) * (y r i * (v j ⬝ᵥ r)) -
      c ^ 2 * ((v i ⬝ᵥ r) * (v j ⬝ᵥ r))) ≤ y r ⬝ᵥ D *ᵥ y r := by
    intro r
    set g : ι → ℝ := fun i ↦ v i ⬝ᵥ r
    have h := hD.dotProduct_mulVec_nonneg (y r - c • g)
    rw [star_trivial] at h
    have hDt : Dᵀ = D := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hD.isHermitian.eq
    have hcomm : g ⬝ᵥ D *ᵥ y r = y r ⬝ᵥ D *ᵥ g := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hDt, dotProduct_comm]
    have key : ∀ Y G : ι → ℝ, ∑ i, ∑ j, D i j * ((2 * c) * (Y i * G j) - c ^ 2 * (G i * G j)) =
        (2 * c) * (Y ⬝ᵥ D *ᵥ G) - c ^ 2 * (G ⬝ᵥ D *ᵥ G) := fun Y G ↦ by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [key (y r) g]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcomm] at h
    nlinarith
  have hlow : 2 / Real.pi * (D * W).trace =
      ∫ r, ∑ i, ∑ j, D i j * ((2 * c) * (y r i * (v j ⬝ᵥ r)) -
        c ^ 2 * ((v i ⬝ᵥ r) * (v j ⬝ᵥ r))) ∂(stdGaussianPi ι) := by
    have hint : ∀ i j, Integrable (fun r ↦ D i j * ((2 * c) * (y r i * (v j ⬝ᵥ r)) -
        c ^ 2 * ((v i ⬝ᵥ r) * (v j ⬝ᵥ r)))) (stdGaussianPi ι) := fun i j ↦
      (((hyg_int i j).const_mul _).sub ((hgg_int i j).const_mul _)).const_mul _
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul]
    simp_rw [integral_sub ((hyg_int _ _).const_mul _) ((hgg_int _ _).const_mul _),
      integral_const_mul, hyg, integral_dot_mul_dot, ← hWv]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : W j i = W i j := by simpa using hW.isHermitian.apply i j
    rw [hsym, ← hc2]
    ring
  have hY_int : Integrable (fun r ↦ y r ⬝ᵥ D *ᵥ y r) (stdGaussianPi ι) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    refine ((hyy_int i j).const_mul (D i j)).congr (ae_of_all _ fun r ↦ ?_)
    ring
  obtain ⟨r, hr⟩ := exists_integral_le hY_int
  refine ⟨y r, hysq r, ?_⟩
  rw [hlow]
  refine (integral_mono ?_ hY_int hpt).trans hr
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (((hyg_int i j).const_mul _).sub ((hgg_int i j).const_mul _)).const_mul _

end Rounding

/-! ### Lemma 1 -/

private lemma dot_sum_smul (l : κ → ℝ) (D : κ → Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (∑ i, l i • D i) *ᵥ x = ∑ i, l i * (x ⬝ᵥ D i *ᵥ x) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The quadratic program of Lemma 1 attains its maximum. -/
theorem exists_isGreatest_qcqpValues {D₀ : Matrix ι ι ℝ} {D : κ → Matrix ι ι ℝ} {c : κ → ℝ}
    (hSlater : ∃ x : ι → ℝ, ∀ i, x ⬝ᵥ D i *ᵥ x < c i)
    (hcomb : ∃ μ : κ → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i • D i).PosDef) :
    ∃ p, IsGreatest (qcqpValues D₀ D c) p := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  obtain ⟨μ, hμ, hpd⟩ := hcomb
  obtain ⟨a, ha, hle⟩ := PaperLib.Matrix.PosDef.exists_pos_le_dotProduct_mulVec hpd
  set F := {x : ι → ℝ | ∀ i, x ⬝ᵥ D i *ᵥ x ≤ c i} with hF
  have hcont : ∀ M : Matrix ι ι ℝ, Continuous fun x : ι → ℝ ↦ x ⬝ᵥ M *ᵥ x := fun M ↦ by
    simp only [dotProduct, mulVec]
    fun_prop
  have hclosed : IsClosed F := by
    rw [hF, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (hcont _) continuous_const
  set b := (∑ i, μ i * c i) / a with hb
  have hsub : F ⊆ Set.univ.pi fun _ ↦ Set.Icc (-√b) √b := by
    intro x hx i _
    have h1 : ∑ i, μ i * (x ⬝ᵥ D i *ᵥ x) ≤ ∑ i, μ i * c i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (hμ i)
    have h2 := hle x
    rw [dot_sum_smul] at h2
    have h3 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h4 : x i ^ 2 ≤ b := by
      rw [hb, le_div_iff₀ ha]
      nlinarith
    exact abs_le.mp (Real.abs_le_sqrt h4)
  have hcompact : IsCompact F :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn ⟨x₀, fun i ↦ (hx₀ i).le⟩ (hcont D₀).continuousOn
  refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hmax hz

/-- The dual SDP of Lemma 1 attains its minimum. -/
theorem exists_isLeast_qcqpDualValues {D₀ : Matrix ι ι ℝ} (hD₀ : D₀.IsSymm)
    {D : κ → Matrix ι ι ℝ} {c : κ → ℝ}
    (hSlater : ∃ x : ι → ℝ, ∀ i, x ⬝ᵥ D i *ᵥ x < c i)
    (hcomb : ∃ μ : κ → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i • D i).PosDef) :
    ∃ d, IsLeast (qcqpDualValues D₀ D c) d := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  obtain ⟨μ, hμ, hpd⟩ := hcomb
  obtain ⟨t, ht, hpsd⟩ := hpd.exists_nonneg_posSemidef_add_smul
    (isHermitian_iff_isSymm.mpr hD₀.neg)
  set F := {l : κ → ℝ | (∀ i, 0 ≤ l i) ∧ (∑ i, l i • D i - D₀).PosSemidef} with hF
  have hmem : t • μ ∈ F := by
    refine ⟨fun i ↦ mul_nonneg ht (hμ i), ?_⟩
    convert hpsd using 1
    rw [Finset.smul_sum, sub_eq_neg_add]
    simp [smul_smul]
  have hcont : Continuous fun l : κ → ℝ ↦ ∑ i, l i • D i - D₀ := by fun_prop
  have hclosed : IsClosed F := by
    have h1 : IsClosed {l : κ → ℝ | ∀ i, 0 ≤ l i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    exact h1.inter ((isClosed_setOfPred_posSemidef (n := ι) (R := ℝ)).preimage hcont)
  have hobj : Continuous fun l : κ → ℝ ↦ ∑ i, c i * l i := by fun_prop
  set v₀ := ∑ i, c i * (t • μ) i with hv₀
  -- on the sublevel set every multiplier is bounded
  have hbound : ∀ l ∈ F, ∑ i, c i * l i ≤ v₀ → ∀ i,
      l i ≤ (v₀ - x₀ ⬝ᵥ D₀ *ᵥ x₀) / (c i - x₀ ⬝ᵥ D i *ᵥ x₀) := by
    intro l hl hlv i
    have h := hl.2.dotProduct_mulVec_nonneg x₀
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dot_sum_smul] at h
    have h1 : l i * (c i - x₀ ⬝ᵥ D i *ᵥ x₀) ≤ ∑ j, l j * (c j - x₀ ⬝ᵥ D j *ᵥ x₀) :=
      Finset.single_le_sum (f := fun j ↦ l j * (c j - x₀ ⬝ᵥ D j *ᵥ x₀))
        (fun j _ ↦ mul_nonneg (hl.1 j) (sub_nonneg.mpr (hx₀ j).le)) (Finset.mem_univ i)
    have h2 : ∑ j, l j * (c j - x₀ ⬝ᵥ D j *ᵥ x₀) =
        ∑ j, c j * l j - ∑ j, l j * (x₀ ⬝ᵥ D j *ᵥ x₀) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [le_div_iff₀ (sub_pos.mpr (hx₀ i))]
    linarith
  set B : Set (κ → ℝ) := Set.univ.pi fun i ↦
    Set.Icc 0 ((v₀ - x₀ ⬝ᵥ D₀ *ᵥ x₀) / (c i - x₀ ⬝ᵥ D i *ᵥ x₀)) with hB
  have hcompact : IsCompact (B ∩ F) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right hclosed
  have hmemB : t • μ ∈ B ∩ F := ⟨fun i _ ↦ ⟨hmem.1 i, hbound _ hmem le_rfl i⟩, hmem⟩
  obtain ⟨l, hl, hmin⟩ := hcompact.exists_isMinOn ⟨_, hmemB⟩ hobj.continuousOn
  refine ⟨_, ⟨l, hl.2.1, hl.2.2, rfl⟩, ?_⟩
  rintro _ ⟨l', hl', hpsd', rfl⟩
  rcases le_total (∑ i, c i * l' i) v₀ with h | h
  · exact hmin ⟨fun i _ ↦ ⟨hl' i, hbound l' ⟨hl', hpsd'⟩ h i⟩, hl', hpsd'⟩
  · exact (hmin hmemB).trans h

/-- **Lemma 1** (Ye 1999, Theorem 2; Ben-Tal and Nemirovski 2001, Proposition 4.10.5).  Let
`D_1, …, D_q` be symmetric matrices which commute with each other, assume that Slater's condition
holds and that some combination of the `D_i` with nonnegative coefficients is positive definite, and
let `D₀ ⪰ 0`.  Then the maximum `p̄*` of `xᵀ D₀ x` subject to `xᵀ D_i x ≤ c_i` and the minimum `d̄*`
of the dual SDP are attained and `p̄* ≥ (2/π) d̄*`. -/
theorem two_div_pi_mul_dual_le {D₀ : Matrix ι ι ℝ} {D : κ → Matrix ι ι ℝ} {c : κ → ℝ}
    (hDs : ∀ i, (D i).IsSymm) (hDc : Pairwise fun i j ↦ Commute (D i) (D j))
    (hSlater : ∃ x : ι → ℝ, ∀ i, x ⬝ᵥ D i *ᵥ x < c i)
    (hcomb : ∃ μ : κ → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i • D i).PosDef) (hD₀ : D₀.PosSemidef) :
    ∃ p d, IsGreatest (qcqpValues D₀ D c) p ∧ IsLeast (qcqpDualValues D₀ D c) d ∧
      2 / Real.pi * d ≤ p := by
  classical
  have hD₀s : D₀.IsSymm := isHermitian_iff_isSymm.mp hD₀.isHermitian
  obtain ⟨p, hp⟩ := exists_isGreatest_qcqpValues (D₀ := D₀) hSlater hcomb
  obtain ⟨d, hd⟩ := exists_isLeast_qcqpDualValues hD₀s hSlater hcomb
  refine ⟨p, d, hp, hd, ?_⟩
  obtain ⟨μ, hμ, hpd⟩ := hcomb
  obtain ⟨t, ht, hpsd⟩ := hpd.exists_nonneg_posSemidef_add_smul
    (isHermitian_iff_isSymm.mpr hD₀s.neg)
  -- an optimal solution of the semidefinite relaxation, from conic duality
  let L : (κ → ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun l ↦ ∑ i, l i • D i
      map_add' := fun l l' ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a l ↦ by simp [smul_smul, Finset.smul_sum] }
  have hslater : (L ((t + 1) • μ) - D₀).PosDef := by
    have h := hpd.add_posSemidef hpsd
    have hL : L ((t + 1) • μ) = (t + 1) • ∑ i, μ i • D i := L.map_smul _ _
    convert h using 1
    rw [hL, add_smul, one_smul]
    abel
  obtain ⟨W, hW, hdW, hWle⟩ := Optimization.exists_psd_dual_of_bound
    (P := {l : κ → ℝ | ∀ i, 0 ≤ l i}) (fun _ ↦ le_rfl)
    (fun x hx y hy i ↦ add_nonneg (hx i) (hy i)) (fun a x ha hx i ↦ mul_nonneg ha (hx i)) L
    (fun l _ ↦ by
      change (∑ i, l i • D i)ᵀ = _
      rw [Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (hDs i).eq])
    (φ := fun l ↦ ∑ i, c i * l i)
    (fun x _ y _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun a x _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    hD₀s (p₀ := (t + 1) • μ) (fun i ↦ mul_nonneg (by linarith) (hμ i)) hslater (B := d)
    (fun l hl hlp ↦ hd.2 ⟨l, hl, hlp, rfl⟩)
  have hWi : ∀ i, (D i * W).trace ≤ c i := fun i ↦ by
    have h := hWle (Pi.single i 1) (fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj])
    simpa [L, Pi.single_apply, ite_smul] using h
  -- simultaneous diagonalisation
  obtain ⟨U, hU, hdiag⟩ :=
    Matrix.exists_mem_orthogonalGroup_forall_diagonal_of_pairwise_commute D hDs hDc
  choose e he using hdiag
  have hUU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  have hconj : ∀ M : Matrix ι ι ℝ, (Uᵀ * M * U * (Uᵀ * W * U)).trace = (M * W).trace := fun M ↦ by
    calc (Uᵀ * M * U * (Uᵀ * W * U)).trace = (Uᵀ * (M * (U * Uᵀ) * W * U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (M * W * (U * Uᵀ)).trace := by
          rw [hUU, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU]
      _ = (M * W).trace := by rw [hUU, Matrix.mul_one]
  have hquad : ∀ (M : Matrix ι ι ℝ) (y : ι → ℝ),
      (U *ᵥ y) ⬝ᵥ M *ᵥ (U *ᵥ y) = y ⬝ᵥ (Uᵀ * M * U) *ᵥ y := fun M y ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec y Uᵀ, vecMul_transpose]
  have hpsdU : ∀ {M : Matrix ι ι ℝ}, M.PosSemidef → (Uᵀ * M * U).PosSemidef := fun hM ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same U
  obtain ⟨y, hy, hround⟩ := exists_sign_rounding (hpsdU hD₀) (hpsdU hW)
  rw [hconj] at hround
  have hfeas : ∀ i, (U *ᵥ y) ⬝ᵥ D i *ᵥ (U *ᵥ y) ≤ c i := fun i ↦ by
    refine le_of_eq_of_le ?_ (hWi i)
    rw [hquad, ← hconj, he]
    simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hy j]
    ring
  calc 2 / Real.pi * d ≤ 2 / Real.pi * (D₀ * W).trace :=
        mul_le_mul_of_nonneg_left hdW (by positivity)
    _ ≤ y ⬝ᵥ (Uᵀ * D₀ * U) *ᵥ y := hround
    _ = (U *ᵥ y) ⬝ᵥ D₀ *ᵥ (U *ᵥ y) := (hquad D₀ y).symm
    _ ≤ p := hp.2 ⟨_, hfeas, rfl⟩

end Papers.arxiv_2202_13763
