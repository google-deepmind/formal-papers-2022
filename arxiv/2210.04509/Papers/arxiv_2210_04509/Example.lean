module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sema Kazan, Cumali Yıldırım, "Screen Almost
   Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds", arXiv:2210.04509,
   https://arxiv.org/abs/2210.04509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04509.CurvedCounterexamplesBase
public import Papers.arxiv_2210_04509.CurvedFrame
public import Papers.arxiv_2210_04509.ExampleAmbient
public import Papers.arxiv_2210_04509.ExampleModel

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Example 1: A Proper SASI-Lightlike Submanifold of `ℝ¹²₂`

This module provides:
1. The tangent-plane `SASISubmanifold` model `ex1SASI` on `ex1LinearMap : ℝ⁷ → ℝ¹²₂` at the regular
   basepoint `(0, 0, π/2, 0, 0, 0, 0)` with `α = β = 0`, together with properness
   (`ex1SASI_isProper`).
2. The full nonlinear `SASISubmanifold` instantiation `example1SASI α β` on the open regular domain
   `Example1Domain = {y : ℝ⁷ | y 2 ≠ 0}` for arbitrary parameters `α, β : ℝ`
   (`arXiv:2210.04509v1`, `main.tex:485-564`), explicit differential verification
   (`mfderiv_example1Map_apply`), and properness (`example1SASI_isProper`).
3. Counterexample `erratum_example1_W2_sign` for the sign discrepancy in `W₂` at `main.tex:541`.

## Main declarations

- `Papers.arxiv_2210_04509.Example1Domain`, `example1Restrict`, `example1Data`,
  `example1Lightlike`, `example1SASI`, `example1SASI_isProper`: full nonlinear `SASISubmanifold`
  instantiation and properness theorem for Example 1 (`main.tex:485-564`) with arbitrary `α, β`.
- `Papers.arxiv_2210_04509.example1FDeriv`, `mfderiv_example1Map_apply`,
  `mfderiv_example1Map_basepoint`: explicit differential of `example1Map α β`.
- `Papers.arxiv_2210_04509.ex1SASI`, `ex1SASI_isProper`: constant tangent-plane `SASISubmanifold`
  model at `(0, 0, π/2, 0, 0, 0, 0)` (`α = β = 0`) and properness witness.
- `Papers.arxiv_2210_04509.erratum_example1_W2_sign`: sign discrepancy in `W₂` (`main.tex:541`).

## Formalization Notes

- `main.tex:541`: For `F₇ = -sin l ∂x₉ + cos l ∂x₁₀`, `\bar{J} F₇ = -cos l ∂x₉ - sin l ∂x₁₀`,
  whereas `W₂` is printed as `-cos l ∂x₉ + sin l ∂x₁₀` (`erratum_example1_W2_sign`).
-/

public section

open Bundle FiberBundle Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

theorem ex1_ortho_D_Dstar_aux :
    ∀ u ∈ ex1DSub, ∀ v ∈ ex1DstarSub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
  simp

theorem ex1_ortho_D_D0_aux :
    ∀ u ∈ ex1DSub, ∀ v ∈ ex1D0Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
  simp

theorem ex1_ortho_D_D1_aux :
    ∀ u ∈ ex1DSub, ∀ v ∈ ex1D1Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
  simp

theorem ex1_ortho_Dstar_D0_aux :
    ∀ u ∈ ex1DstarSub, ∀ v ∈ ex1D0Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_singleton] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  simp

theorem ex1_ortho_Dstar_D1_aux :
    ∀ u ∈ ex1DstarSub, ∀ v ∈ ex1D1Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_singleton] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  simp

theorem ex1_ortho_D0_D1_aux :
    ∀ u ∈ ex1D0Sub, ∀ v ∈ ex1D1Sub, indefR12Bilin (ex1LinearMap u) (ex1LinearMap v) = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_singleton] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  simp

theorem ex1_rad_inv_aux :
    ∀ ξ ∈ ex1RadSub, ∃ η ∈ ex1RadSub, indefR12J₀ (ex1LinearMap ξ) = ex1LinearMap η := by
  intro ξ hξ
  rw [Submodule.mem_span_pair] at hξ; rcases hξ with ⟨a, b, rfl⟩
  refine ⟨-b • e7 0 + a • e7 1,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_⟩
  rw [indefR12J₀_apply]
  ext i; fin_cases i <;> simp

theorem ex1_D_inv_aux :
    ∀ u ∈ ex1DSub, ∃ v ∈ ex1DSub, indefR12J₀ (ex1LinearMap u) = ex1LinearMap v := by
  intro u hu
  rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
  refine ⟨-b • e7 4 + a • e7 5,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), ?_⟩
  rw [indefR12J₀_apply]
  ext i; fin_cases i <;> simp

theorem ex1_Dstar_antiInv_aux :
    ∀ u ∈ ex1DstarSub, indefR12J₀ (ex1LinearMap u) ∈ ex1ScreenTransvSub := by
  intro u hu
  rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
  have hJ : indefR12J₀ (ex1LinearMap (a • e7 6)) = a • ex1W2 0 := by
    rw [indefR12J₀_apply]
    ext i; fin_cases i <;> simp
  rw [hJ]
  exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem ex1_ortho_JDstar_D2_aux :
    ∀ u ∈ Submodule.map indefR12J₀.toLinearMap
        (Submodule.map ex1LinearMap.toLinearMap ex1DstarSub),
      ∀ v ∈ ex1D2Sub, indefR12Bilin u v = 0 := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ v hv
  change w ∈ Submodule.span ℝ {e7 6} at hw
  rw [Submodule.mem_span_singleton] at hw hv
  rcases hw with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  rw [ContinuousLinearMap.coe_coe, indefR12J₀_apply]
  simp

theorem ex1_ortho_JDstar_D3_aux :
    ∀ u ∈ Submodule.map indefR12J₀.toLinearMap
        (Submodule.map ex1LinearMap.toLinearMap ex1DstarSub),
      ∀ v ∈ ex1D3Sub, indefR12Bilin u v = 0 := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ v hv
  change w ∈ Submodule.span ℝ {e7 6} at hw
  rw [Submodule.mem_span_singleton] at hw hv
  rcases hw with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  rw [ContinuousLinearMap.coe_coe, indefR12J₀_apply]
  simp

theorem ex1_ortho_D2_D3_aux :
    ∀ u ∈ ex1D2Sub, ∀ v ∈ ex1D3Sub, indefR12Bilin u v = 0 := by
  intro u hu v hv
  rw [Submodule.mem_span_singleton] at hu hv
  rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
  simp

theorem ex1_sup_screenTransv_eq_aux :
    Submodule.map indefR12J₀.toLinearMap
        (Submodule.map ex1LinearMap.toLinearMap ex1DstarSub) ⊔ (ex1D2Sub ⊔ ex1D3Sub) =
      ex1ScreenTransvSub := by
  congr 1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    change w ∈ Submodule.span ℝ {e7 6} at hw
    rw [Submodule.mem_span_singleton] at hw; rcases hw with ⟨a, rfl⟩
    change indefR12J₀ (ex1LinearMap (a • e7 6)) ∈ ex1JDstarSub
    have hJ : indefR12J₀ (ex1LinearMap (a • e7 6)) = a • ex1W2 0 := by
      rw [indefR12J₀_apply]
      ext i; fin_cases i <;> simp
    rw [hJ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro z hz
    rw [Submodule.mem_span_singleton] at hz; rcases hz with ⟨a, rfl⟩
    refine ⟨ex1LinearMap (a • e7 6),
      ⟨a • e7 6, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩, ?_⟩
    rw [ContinuousLinearMap.coe_coe, indefR12J₀_apply]
    ext i; fin_cases i <;> simp

theorem ex1_J_D0_aux :
    ∀ u ∈ ex1D0Sub,
      indefR12J₀ (ex1LinearMap u) ∈ Submodule.map ex1LinearMap.toLinearMap ex1D1Sub ⊔ ex1D2Sub := by
  intro u hu
  rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
  have hJ : indefR12J₀ (ex1LinearMap (a • e7 2)) =
      ex1LinearMap ((a * (Real.pi / 2)⁻¹) • e7 3) + a • ex1W1 (Real.pi / 2) := by
    rw [indefR12J₀_apply]
    ext i; fin_cases i <;> simp; field_simp [Real.pi_ne_zero]
  rw [hJ]
  exact Submodule.add_mem_sup
    ⟨(a * (Real.pi / 2)⁻¹) • e7 3, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem ex1_J_D1_aux :
    ∀ u ∈ ex1D1Sub,
      indefR12J₀ (ex1LinearMap u) ∈ Submodule.map ex1LinearMap.toLinearMap ex1D0Sub ⊔ ex1D3Sub := by
  intro u hu
  rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
  have hJ : indefR12J₀ (ex1LinearMap (a • e7 3)) =
      ex1LinearMap (-(a * (Real.pi / 4)) • e7 2) + (a * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 := by
    rw [indefR12J₀_apply]
    ext i; fin_cases i <;> simp; ring
  rw [hJ]
  exact Submodule.add_mem_sup
    ⟨-(a * (Real.pi / 4)) • e7 2, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem ex1_ltr_inv_aux :
    ∀ N₁ ∈ ex1LtrSub, indefR12J₀ N₁ ∈ ex1LtrSub := by
  intro N₁ hN
  rw [Submodule.mem_span_pair] at hN; rcases hN with ⟨a, b, rfl⟩
  have h1 : indefR12J₀ (ex1N1 0) = ex1N2 0 :=
    (ex1_J_relations 0 0 (Real.pi / 2) 0 0 (by positivity)).2.2.2.1
  have h2 : indefR12J₀ (ex1N2 0) = -ex1N1 0 := by
    have := congrArg indefR12J₀ h1
    rw [indefR12J₀_sq] at this
    exact this.symm
  rw [map_add, map_smul, map_smul, h1, h2, smul_neg]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem ex1_J_D2_aux :
    ∀ Z ∈ ex1D2Sub,
      indefR12J₀ Z ∈ Submodule.map ex1LinearMap.toLinearMap ex1D0Sub ⊔ ex1D3Sub := by
  intro Z hZ
  rw [Submodule.mem_span_singleton] at hZ; rcases hZ with ⟨a, rfl⟩
  have h1 : indefR12J₀ (ex1W1 (Real.pi / 2)) =
      -(1 / 2 : ℝ) • ex1F3 (Real.pi / 2) 0 - (1 / 2 : ℝ) • ex1W3 (Real.pi / 2) 0 :=
    (ex1_J_relations 0 0 (Real.pi / 2) 0 0 (by positivity)).2.2.2.2.2.2.1
  rw [map_smul, h1, smul_sub, sub_eq_add_neg, smul_smul, smul_smul, ← ex1LinearMap_e7_2,
    ← map_smul, ← neg_smul]
  exact Submodule.add_mem_sup
    ⟨(a * -(1 / 2 : ℝ)) • e7 2,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

theorem ex1_J_D3_aux :
    ∀ Z ∈ ex1D3Sub,
      indefR12J₀ Z ∈ Submodule.map ex1LinearMap.toLinearMap ex1D1Sub ⊔ ex1D2Sub := by
  intro Z hZ
  rw [Submodule.mem_span_singleton] at hZ; rcases hZ with ⟨a, rfl⟩
  have h1 : indefR12J₀ (ex1W3 (Real.pi / 2) 0) =
      ex1W1 (Real.pi / 2) - (Real.pi / 2)⁻¹ • ex1F4 (Real.pi / 2) 0 :=
    (ex1_J_relations 0 0 (Real.pi / 2) 0 0 (by positivity)).2.2.2.2.2.2.2
  rw [map_smul, h1, smul_sub, sub_eq_add_neg, add_comm, smul_smul, ← ex1LinearMap_e7_3,
    ← neg_smul, ← mul_neg, ← map_smul]
  exact Submodule.add_mem_sup
    ⟨(a * -(Real.pi / 2)⁻¹) • e7 3,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), rfl⟩
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

theorem ex1_J_Dplus_decomp (a b : ℝ) :
    indefR12J₀ (ex1LinearMap (a • e7 2 + b • e7 3)) =
      ex1LinearMap ((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2) +
        (a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) := by
  rw [indefR12J₀_apply]
  ext i; fin_cases i
  all_goals
    rw [ex1LinearMap_apply, ex1LinearMap_apply]
    simp
  all_goals
    field_simp [Real.pi_ne_zero]
  ring

theorem ex1_tanProj_apply (x : V7) (v : V7) (Z : V12) (hZ : Z ∈ ex1ScreenTransvSub) :
    tangentV7ToV7 (ex1Lightlike.tanProj x (v12ToTangentV12 (ex1LinearMap x)
      (ex1LinearMap v + Z))) = v := by
  have h1 : ex1Lightlike.tanProj x
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x (v7ToTangentV7 x v) +
        v12ToTangentV12 (ex1LinearMap x) Z) = v7ToTangentV7 x v := by
    rw [map_add, ex1Lightlike.tanProj_mfderiv,
      ex1Lightlike.tanProj_of_mem_screenTransversal x (Z := v12ToTangentV12 (ex1LinearMap x) Z) hZ,
      add_zero]
  have h2 : v12ToTangentV12 (ex1LinearMap x) (ex1LinearMap v + Z) =
      mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x (v7ToTangentV7 x v) +
        v12ToTangentV12 (ex1LinearMap x) Z := by
    rw [mfderiv_ex1LinearMap]
    rfl
  rw [h2, h1]
  rfl

theorem ex1_screenTransvProj_apply (x : V7) (v : V7) (Z : V12) (hZ : Z ∈ ex1ScreenTransvSub) :
    tangentV12ToV12 ((ex1Lightlike.screenTransvProj x (v12ToTangentV12 (ex1LinearMap x)
      (ex1LinearMap v + Z)) : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x))) = Z := by
  have h1 : ex1Lightlike.screenTransvProj x
      (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x (v7ToTangentV7 x v) +
        v12ToTangentV12 (ex1LinearMap x) Z) =
      (⟨v12ToTangentV12 (ex1LinearMap x) Z, hZ⟩ : ↥(ex1Lightlike.screenTransversal x)) := by
    apply Subtype.ext
    rw [map_add, Submodule.coe_add, ex1Lightlike.screenTransvProj_mfderiv, zero_add]
    exact ex1Lightlike.screenTransvProj_of_mem_screenTransversal x
      (Z := v12ToTangentV12 (ex1LinearMap x) Z) hZ
  have h2 : v12ToTangentV12 (ex1LinearMap x) (ex1LinearMap v + Z) =
      mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) ex1LinearMap x (v7ToTangentV7 x v) +
        v12ToTangentV12 (ex1LinearMap x) Z := by
    rw [mfderiv_ex1LinearMap]
    rfl
  rw [h2, h1]
  rfl

/-- Constant tangent-plane `SASISubmanifold` model for Example 1 (`ex1LinearMap` at
`(0, 0, π/2, 0, 0, 0, 0)` with `α = β = 0`; see `example1SASI` for the full nonlinear immersion). -/
@[expose] def ex1SASI : SASISubmanifold ex1Lightlike indefR12IsKaehler where
  D _ := ex1DSub
  Dstar _ := ex1DstarSub
  D0 _ := ex1D0Sub
  D1 _ := ex1D1Sub
  D2 _ := ex1D2Sub
  D3 _ := ex1D3Sub
  D_le_screen _ := le_sup_of_le_left le_sup_left
  Dstar_le_screen _ := le_sup_of_le_left le_sup_right
  D0_le_screen _ := le_sup_of_le_right le_sup_left
  D1_le_screen _ := le_sup_of_le_right le_sup_right
  D2_le_screenTransversal _ := le_sup_of_le_right le_sup_left
  D3_le_screenTransversal _ := le_sup_of_le_right le_sup_right
  sup_screen_eq _ := rfl
  ortho_D_Dstar x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_D_Dstar_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_D_D0 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_D_D0_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_D_D1 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_D_D1_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_Dstar_D0 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_Dstar_D0_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_Dstar_D1 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_Dstar_D1_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  ortho_D0_D1 x {u v} hu hv := by
    rw [ex1_inducedMetric_eq]
    exact ex1_ortho_D0_D1_aux (tangentV7ToV7 u) hu (tangentV7ToV7 v) hv
  sup_screenTransversal_eq _ := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap, ex1Lightlike_screenTransversal]
    exact ex1_sup_screenTransv_eq_aux
  ortho_D2_D3 x {u v} hu hv := by
    rw [ex1_ambientMetric_eq]
    exact ex1_ortho_D2_D3_aux (tangentV12ToV12 u) hu (tangentV12ToV12 v) hv
  D_invariant _ {u} hu := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_D_inv_aux (tangentV7ToV7 u) hu
  Dstar_antiInvariant _ {u} hu := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap, ex1Lightlike_screenTransversal]
    exact ex1_Dstar_antiInv_aux (tangentV7ToV7 u) hu
  rad_invariant x {ξ} hξ := by
    have hrad := congrFun ex1_rad_eq x
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    obtain ⟨η, hη, heq⟩ := ex1_rad_inv_aux (tangentV7ToV7 ξ) (hrad ▸ hξ)
    exact ⟨v7ToTangentV7 x η, hrad.symm ▸ hη, heq⟩
  ltr_invariant _ {N₁} hN := by
    simp only [indefR12J_toEndomorphism]
    exact ex1_ltr_inv_aux (tangentV12ToV12 N₁) hN
  J_D0_subset _ {u} hu := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_J_D0_aux (tangentV7ToV7 u) hu
  J_D1_subset _ {u} hu := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_J_D1_aux (tangentV7ToV7 u) hu
  J_D2_subset _ {Z} hZ := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_J_D2_aux (tangentV12ToV12 Z) hZ
  J_D3_subset _ {Z} hZ := by
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    exact ex1_J_D3_aux (tangentV12ToV12 Z) hZ
  mu_subset_transvJ_Dplus x {Z} hZ := by
    have hZ₀ : tangentV12ToV12 Z ∈ ex1D2Sub ⊔ ex1D3Sub := hZ
    rcases Submodule.mem_sup.mp hZ₀ with ⟨Z2, hZ2, Z3, hZ3, hZeq⟩
    rw [Submodule.mem_span_singleton] at hZ2 hZ3
    rcases hZ2 with ⟨a, rfl⟩; rcases hZ3 with ⟨b, rfl⟩
    let w₀ : V7 := a • e7 2 + (b * (Real.pi / 4)⁻¹) • e7 3
    have hw₀ : w₀ ∈ ex1D0Sub ⊔ ex1D1Sub :=
      Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    refine ⟨v7ToTangentV7 x w₀, hw₀, ?_⟩
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    have hmem : a • ex1W1 (Real.pi / 2) +
        (b * (Real.pi / 4)⁻¹ * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 ∈ ex1ScreenTransvSub :=
      Submodule.mem_sup_right
        (Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
    have hp := ex1_screenTransvProj_apply x
      ((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)⁻¹ * (Real.pi / 4)) • e7 2)
      (a • ex1W1 (Real.pi / 2) +
        (b * (Real.pi / 4)⁻¹ * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) hmem
    change tangentV12ToV12 ((ex1Lightlike.screenTransvProj x (v12ToTangentV12 (ex1LinearMap x)
      (indefR12J₀ (ex1LinearMap w₀))) : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x))) =
      tangentV12ToV12 Z
    rw [show w₀ = a • e7 2 + (b * (Real.pi / 4)⁻¹) • e7 3 from rfl, ex1_J_Dplus_decomp, hp,
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, hZeq]
  tanJ_ne_zero_of_mem_Dplus x {u} hu hne := by
    have hu₀ : tangentV7ToV7 u ∈ ex1D0Sub ⊔ ex1D1Sub := hu
    rcases Submodule.mem_sup.mp hu₀ with ⟨u0, hu0, u1, hu1, hEq⟩
    rw [Submodule.mem_span_singleton] at hu0 hu1
    rcases hu0 with ⟨a, rfl⟩; rcases hu1 with ⟨b, rfl⟩
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    have hmem : a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 ∈
        ex1ScreenTransvSub :=
      Submodule.mem_sup_right
        (Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
    have hp := ex1_tanProj_apply x
      ((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2)
      (a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) hmem
    intro h0
    have h0' : tangentV7ToV7 (ex1Lightlike.tanProj x (v12ToTangentV12 (ex1LinearMap x)
        (indefR12J₀ (ex1LinearMap (tangentV7ToV7 u))))) = 0 :=
      congrArg tangentV7ToV7 h0
    rw [← hEq, ex1_J_Dplus_decomp, hp] at h0'
    have h2 : (((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2 : V7) 2) = 0 :=
      congrFun (congrArg WithLp.ofLp h0') 2
    have h3 : (((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2 : V7) 3) = 0 :=
      congrFun (congrArg WithLp.ofLp h0') 3
    have ha : a = 0 := by simpa using h3
    have hb : b = 0 := by simpa using h2
    exact hne (by
      change tangentV7ToV7 u = 0
      rw [← hEq, ha, hb]
      simp)
  transvJ_ne_zero_of_mem_Dplus x {u} hu hne := by
    have hu₀ : tangentV7ToV7 u ∈ ex1D0Sub ⊔ ex1D1Sub := hu
    rcases Submodule.mem_sup.mp hu₀ with ⟨u0, hu0, u1, hu1, hEq⟩
    rw [Submodule.mem_span_singleton] at hu0 hu1
    rcases hu0 with ⟨a, rfl⟩; rcases hu1 with ⟨b, rfl⟩
    simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap]
    have hmem : a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 ∈
        ex1ScreenTransvSub :=
      Submodule.mem_sup_right
        (Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
    have hp := ex1_screenTransvProj_apply x
      ((a * (Real.pi / 2)⁻¹) • e7 3 - (b * (Real.pi / 4)) • e7 2)
      (a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) hmem
    intro h0
    have h0' : tangentV12ToV12 ((ex1Lightlike.screenTransvProj x
        (v12ToTangentV12 (ex1LinearMap x)
          (indefR12J₀ (ex1LinearMap (tangentV7ToV7 u)))) :
        TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x))) = 0 :=
      congrArg (fun s : ↥(ex1Lightlike.screenTransversal x) ↦ tangentV12ToV12 s.1) h0
    rw [← hEq, ex1_J_Dplus_decomp, hp] at h0'
    have h3 : ((a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 : V12) 3) =
        0 := congrFun (congrArg WithLp.ofLp h0') 3
    have h2 : ((a • ex1W1 (Real.pi / 2) + (b * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 : V12) 2) =
        0 := congrFun (congrArg WithLp.ofLp h0') 2
    have ha : a = 0 := by simpa using h3
    have hb : b = 0 := by simpa using h2
    exact hne (by
      change tangentV7ToV7 u = 0
      rw [← hEq, ha, hb]
      simp)

theorem ex1_submodule_ne_bot_of_mem {x : V7} (S : Submodule ℝ (TangentSpace 𝓘(ℝ, V7) x))
    (v : V7) (hv : v7ToTangentV7 x v ∈ S) (hne : v ≠ 0) : S ≠ ⊥ := by
  intro h
  rw [h] at hv
  exact hne hv

theorem ex1_transv_submodule_ne_bot_of_mem {x : V7}
    (S : Submodule ℝ (TangentSpace 𝓘(ℝ, V12) (ex1LinearMap x)))
    (Z : V12) (hZ : v12ToTangentV12 (ex1LinearMap x) Z ∈ S) (hne : Z ≠ 0) : S ≠ ⊥ := by
  intro h
  rw [h] at hZ
  exact hne hZ

/-- Example 1 (`ex1SASI`) is a **proper** SASI-lightlike submanifold (`D ≠ 0, D^* ≠ 0, D_0 ≠ 0,
D_1 ≠ 0, D_2 ≠ 0, D_3 ≠ 0`), and therefore is not screen semi-invariant (`¬ IsSSILightlike`). -/
theorem ex1SASI_isProper :
    ex1SASI.IsProper ∧
      (∀ x : V7, ex1SASI.D x ≠ ⊥ ∧ ex1SASI.Dstar x ≠ ⊥ ∧ ex1SASI.D0 x ≠ ⊥ ∧
        ex1SASI.D1 x ≠ ⊥ ∧ ex1SASI.D2 x ≠ ⊥ ∧ ex1SASI.D3 x ≠ ⊥) ∧
      ¬ IsSSILightlike ex1Lightlike indefR12J := by
  have he7_ne : ∀ i : Fin 7, e7 i ≠ 0 := fun i h ↦ by
    have hi := congrFun (congrArg WithLp.ofLp h) i
    simp at hi
  have he7_2_Dplus : (e7 2 : V7) ∈ ex1D0Sub ⊔ ex1D1Sub :=
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
  have he7_4_D : (e7 4 : V7) ∈ ex1DSub :=
    Submodule.subset_span (Set.mem_insert _ _)
  have he7_6_Dstar : (e7 6 : V7) ∈ ex1DstarSub :=
    Submodule.subset_span (Set.mem_singleton _)
  have he7_2_D0 : (e7 2 : V7) ∈ ex1D0Sub :=
    Submodule.subset_span (Set.mem_singleton _)
  have he7_3_D1 : (e7 3 : V7) ∈ ex1D1Sub :=
    Submodule.subset_span (Set.mem_singleton _)
  have hW1_D2 : ex1W1 (Real.pi / 2) ∈ ex1D2Sub :=
    Submodule.subset_span (Set.mem_singleton _)
  have hW3_D3 : ex1W3 (Real.pi / 2) 0 ∈ ex1D3Sub :=
    Submodule.subset_span (Set.mem_singleton _)
  have hprop : ex1SASI.IsProper := by
    intro x
    refine ⟨⟨⟨v7ToTangentV7 x (e7 2), he7_2_Dplus⟩, 0,
      fun h ↦ he7_ne 2 (congrArg Subtype.val h)⟩⟩
  have hall : ∀ x : V7, ex1SASI.D x ≠ ⊥ ∧ ex1SASI.Dstar x ≠ ⊥ ∧ ex1SASI.D0 x ≠ ⊥ ∧
      ex1SASI.D1 x ≠ ⊥ ∧ ex1SASI.D2 x ≠ ⊥ ∧ ex1SASI.D3 x ≠ ⊥ := by
    intro x
    refine ⟨ex1_submodule_ne_bot_of_mem _ (e7 4) he7_4_D (he7_ne 4),
      ex1_submodule_ne_bot_of_mem _ (e7 6) he7_6_Dstar (he7_ne 6),
      ex1_submodule_ne_bot_of_mem _ (e7 2) he7_2_D0 (he7_ne 2),
      ex1_submodule_ne_bot_of_mem _ (e7 3) he7_3_D1 (he7_ne 3),
      ex1_transv_submodule_ne_bot_of_mem _ (ex1W1 (Real.pi / 2)) hW1_D2 (fun h ↦ by
        have h3 := congrFun (congrArg WithLp.ofLp h) 3
        simp at h3),
      ex1_transv_submodule_ne_bot_of_mem _ (ex1W3 (Real.pi / 2) 0) hW3_D3 (fun h ↦ by
        have h2 := congrFun (congrArg WithLp.ofLp h) 2
        simp at h2)⟩
  refine ⟨hprop, hall, fun hssi ↦ ?_⟩
  have hinv := (ex1SASI.isSSILightlike_iff_Dplus_invariant).mp hssi
  obtain ⟨w, hw, hJw⟩ := hinv 0 (v := v7ToTangentV7 0 (e7 2)) he7_2_Dplus
  simp only [indefR12J_toEndomorphism, mfderiv_ex1LinearMap] at hJw
  have hproj : tangentV12ToV12 ((ex1Lightlike.screenTransvProj 0
      (v12ToTangentV12 (ex1LinearMap 0) (indefR12J₀ (ex1LinearMap (e7 2)))) :
      TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0))) =
      tangentV12ToV12 ((ex1Lightlike.screenTransvProj 0
        (v12ToTangentV12 (ex1LinearMap 0) (ex1LinearMap (tangentV7ToV7 w))) :
        TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0))) :=
    congrArg (fun z : TangentSpace 𝓘(ℝ, V12) (ex1LinearMap 0) ↦
      tangentV12ToV12 (ex1Lightlike.screenTransvProj 0 z).1) hJw
  have hmem : (1 : ℝ) • ex1W1 (Real.pi / 2) + (0 * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0 ∈
      ex1ScreenTransvSub :=
    Submodule.mem_sup_right
      (Submodule.add_mem_sup
        (Submodule.smul_mem ex1D2Sub (1 : ℝ) hW1_D2)
        (Submodule.smul_mem ex1D3Sub (0 * (Real.pi / 4)) hW3_D3))
  have hp := ex1_screenTransvProj_apply 0
    ((1 * (Real.pi / 2)⁻¹) • e7 3 - (0 * (Real.pi / 4)) • e7 2)
    ((1 : ℝ) • ex1W1 (Real.pi / 2) + (0 * (Real.pi / 4)) • ex1W3 (Real.pi / 2) 0) hmem
  have hp0 := ex1_screenTransvProj_apply 0 (tangentV7ToV7 w) 0 (Submodule.zero_mem _)
  rw [add_zero] at hp0
  have heq1 : (e7 2 : V7) = (1 : ℝ) • e7 2 + (0 : ℝ) • e7 3 := by simp
  rw [heq1, ex1_J_Dplus_decomp (1 : ℝ) (0 : ℝ), hp, hp0] at hproj
  have h3 := congrFun (congrArg WithLp.ofLp hproj) 3
  simp at h3

/-! ### 3. Counterexample to the Sign in `W₂` (`main.tex:541`) -/

/-- **Source erratum 1 (`main.tex:541`)**: for `F₇ = -sin l ∂x₉ + cos l ∂x₁₀` and `\bar{J}`
satisfying `\bar{J} ∂x₉ = ∂x₁₀, \bar{J} ∂x₁₀ = -∂x₉`, `\bar{J} F₇ = -cos l ∂x₉ - sin l ∂x₁₀`.
The printed formula `W₂ = -cos l ∂x₉ + sin l ∂x₁₀` fails `\bar{J} F₇ = W₂` whenever
`sin l ≠ 0` (for example at `l = π / 2`). -/
theorem erratum_example1_W2_sign :
    let l : ℝ := Real.pi / 2
    let W₂_printed : V12 := -Real.cos l • e12 8 + Real.sin l • e12 9
    indefR12J₀ (ex1F7 l) ≠ W₂_printed := by
  intro l W₂_printed h
  have h9 := congrFun (congrArg WithLp.ofLp h) 9
  rw [indefR12J₀_apply] at h9
  have h9' : (-1 : ℝ) = 1 := by simpa [l, W₂_printed] using h9
  norm_num at h9'

/-! ### 4. Differential of the Nonlinear Example 1 Immersion (`main.tex:499-520`) -/

/-- Tangent linear map `y' ↦ ∑ ∂_i F(y) y'_i` of `example1Map α β` at `y : V7`. -/
@[expose] def example1FDeriv (α β : ℝ) (y : V7) : V7 →L[ℝ] V12 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        h 0 • ex1F1 α + h 1 • ex1F2 α + h 2 • ex1F3 (y 2) (y 3) +
          h 3 • ex1F4 (y 2) (y 3) + h 4 • ex1F5 β + h 6 • ex1F6 β + h 5 • ex1F7 (y 5)
      map_add' := fun _ _ ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul]
        module
      map_smul' := fun _ _ ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
          RingHom.id_apply] }

theorem example1FDeriv_apply (α β : ℝ) (y h : V7) :
    example1FDeriv α β y h =
      h 0 • ex1F1 α + h 1 • ex1F2 α + h 2 • ex1F3 (y 2) (y 3) +
        h 3 • ex1F4 (y 2) (y 3) + h 4 • ex1F5 β + h 6 • ex1F6 β + h 5 • ex1F7 (y 5) := rfl

private theorem hasFDerivAt_example1Map_pi (α β : ℝ) (y : V7) :
    HasFDerivAt (fun z : V7 ↦ fun i : Fin 12 ↦ example1Map α β z i)
      (ContinuousLinearMap.pi fun i : Fin 12 ↦
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 12 ↦ ℝ) i).comp (example1FDeriv α β y)) y := by
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact (hasFDerivAt_coord 0 y).congr_fderiv (by
      ext h; simp [example1FDeriv_apply])
  · exact (hasFDerivAt_coord 1 y).congr_fderiv (by
      ext h; simp [example1FDeriv_apply])
  · exact (HasFDerivAt.cos (hasFDerivAt_coord 2 y)).neg.congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (HasFDerivAt.sin (hasFDerivAt_coord 2 y)).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact ((HasFDerivAt.neg (hasFDerivAt_coord 2 y)).mul
        (HasFDerivAt.cos (hasFDerivAt_coord 3 y))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact ((HasFDerivAt.neg (hasFDerivAt_coord 2 y)).mul
        (HasFDerivAt.sin (hasFDerivAt_coord 3 y))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (((hasFDerivAt_coord 4 y).mul_const (Real.cos β)).sub
        ((hasFDerivAt_coord 6 y).mul_const (Real.sin β))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (((hasFDerivAt_coord 4 y).mul_const (Real.sin β)).add
        ((hasFDerivAt_coord 6 y).mul_const (Real.cos β))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (HasFDerivAt.cos (hasFDerivAt_coord 5 y)).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (HasFDerivAt.sin (hasFDerivAt_coord 5 y)).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (((hasFDerivAt_coord 0 y).mul_const (Real.cos α)).sub
        ((hasFDerivAt_coord 1 y).mul_const (Real.sin α))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)
  · exact (((hasFDerivAt_coord 0 y).mul_const (Real.sin α)).add
        ((hasFDerivAt_coord 1 y).mul_const (Real.cos α))).congr_fderiv (by
      ext h
      simp [example1FDeriv_apply]
      ring)

/-- **Differential of `example1Map α β` (`main.tex:499-520`)**: at every `y : V7`, the manifold
differential of `example1Map α β` equals `example1FDeriv α β y`, whose coordinate partials along
`(u, v, t, m, n, l, w)` are `F₁, F₂, F₃, F₄, F₅, F₇, F₆`. -/
theorem mfderiv_example1Map_apply (α β : ℝ) (y h : V7) :
    mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map α β) y h =
      h 0 • ex1F1 α + h 1 • ex1F2 α + h 2 • ex1F3 (y 2) (y 3) +
        h 3 • ex1F4 (y 2) (y 3) + h 4 • ex1F5 β + h 6 • ex1F6 β + h 5 • ex1F7 (y 5) := by
  have hcomp : HasFDerivAt (example1Map α β) (example1FDeriv α β y) y := by
    have h1 := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm.hasFDerivAt).comp y
      (hasFDerivAt_example1Map_pi α β y)
    have hfun : ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm ∘
        fun z : V7 ↦ fun i : Fin 12 ↦ example1Map α β z i) = example1Map α β := rfl
    have hder :
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 ↦ ℝ)).symm :
            (Fin 12 → ℝ) →L[ℝ] V12).comp
          (ContinuousLinearMap.pi fun i : Fin 12 ↦
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 12 ↦ ℝ) i).comp (example1FDeriv α β y)) =
          example1FDeriv α β y := by
      ext v j
      rfl
    rw [hfun, hder] at h1
    exact h1
  rw [hcomp.hasMFDerivAt.mfderiv]
  rfl

/-- At `y₀ = (0, 0, π/2, 0, 0, 0, 0)` with `α = β = 0`, the differential of `example1Map`
evaluated on `(y₀, y₁, y₂, y₃, y₄, y₆, y₅)` agrees identically with `ex1LinearMap` on
`(y₀, y₁, y₂, y₃, y₄, y₅, y₆)`. -/
theorem mfderiv_example1Map_basepoint (h : V7) :
    let y₀ : V7 := (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![0, 0, Real.pi / 2, 0, 0, 0, 0]
    let h_swap : V7 := (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![h 0, h 1, h 2, h 3, h 4, h 6, h 5]
    mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map 0 0) y₀ h = ex1LinearMap h_swap := by
  intro y₀ h_swap
  have h1 := mfderiv_example1Map_apply 0 0 y₀ h
  change mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map 0 0) y₀ h = ex1LinearMap h_swap
  rw [h1, ex1LinearMap_apply]
  have hy2 : y₀ 2 = Real.pi / 2 := rfl
  have hy3 : y₀ 3 = 0 := rfl
  have hy5 : y₀ 5 = 0 := rfl
  have hs0 : h_swap 0 = h 0 := rfl
  have hs1 : h_swap 1 = h 1 := rfl
  have hs2 : h_swap 2 = h 2 := rfl
  have hs3 : h_swap 3 = h 3 := rfl
  have hs4 : h_swap 4 = h 4 := rfl
  have hs5 : h_swap 5 = h 6 := rfl
  have hs6 : h_swap 6 = h 5 := rfl
  rw [hy2, hy3, hy5, hs0, hs1, hs2, hs3, hs4, hs5, hs6]

/-! ### 5. Full Nonlinear SASI Instantiation for Example 1 (`main.tex:485-564`) -/

/-- Open regular immersion domain `{y : V7 | y 2 ≠ 0}` (`t ≠ 0`) for the nonlinear Example 1 map
`example1Map α β` (`main.tex:499-564`). -/
@[expose] def Example1Domain : TopologicalSpace.Opens V7 :=
  ⟨{y : V7 | y 2 ≠ 0}, isClosed_singleton.isOpen_compl.preimage (proj7 2).continuous⟩

/-- Restriction of the nonlinear Example 1 map `example1Map α β` to `Example1Domain`. -/
@[expose] def example1Restrict (α β : ℝ) (y : Example1Domain) : V12 := example1Map α β y.1

theorem example1Map_contMDiff (α β : ℝ) :
    ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ (example1Map α β) := by
  refine contMDiff_v12_of_coords fun i ↦ ?_
  fin_cases i
  · exact contDiff_coord7 0
  · exact contDiff_coord7 1
  · exact (contDiff_coord7 2).cos.neg
  · exact (contDiff_coord7 2).sin
  · exact (contDiff_coord7 2).neg.mul (contDiff_coord7 3).cos
  · exact (contDiff_coord7 2).neg.mul (contDiff_coord7 3).sin
  · exact ((contDiff_coord7 4).mul contDiff_const).sub ((contDiff_coord7 6).mul contDiff_const)
  · exact ((contDiff_coord7 4).mul contDiff_const).add ((contDiff_coord7 6).mul contDiff_const)
  · exact (contDiff_coord7 5).cos
  · exact (contDiff_coord7 5).sin
  · exact ((contDiff_coord7 0).mul contDiff_const).sub ((contDiff_coord7 1).mul contDiff_const)
  · exact ((contDiff_coord7 0).mul contDiff_const).add ((contDiff_coord7 1).mul contDiff_const)

theorem example1Restrict_contMDiff (α β : ℝ) :
    ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ (example1Restrict α β) :=
  (example1Map_contMDiff α β).comp contMDiff_subtype_val

theorem example1Restrict_mfderiv (α β : ℝ) (y : Example1Domain) :
    let F : Fin 7 → V12 :=
      ![ex1F1 α, ex1F2 α, ex1F3 (y.1 2) (y.1 3), ex1F4 (y.1 2) (y.1 3),
        ex1F5 β, ex1F7 (y.1 5), ex1F6 β]
    ∀ k : Fin 7,
      tangentV12ToV12
        (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Restrict α β) y (toT7 y (e7 k))) = F k := by
  intro F k
  change tangentV12ToV12
    (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map α β ∘ Subtype.val) y (toT7 y (e7 k))) = F k
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  change mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Map α β) y.1 (e7 k) = F k
  rw [mfderiv_example1Map_apply]
  fin_cases k <;> (simp [F, e7_apply]; rfl)

private theorem v12_8_apply (a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) (i : Fin 12) :
    v12_8 a2 a3 a4 a5 a6 a7 a8 a9 i = ![0, 0, a2, a3, a4, a5, a6, a7, a8, a9, 0, 0] i := rfl

theorem example1_v12_8 (β t m l : ℝ) :
    ex1F3 t m = v12_8 (Real.sin t) (Real.cos t) (-Real.cos m) (-Real.sin m) 0 0 0 0 ∧
    ex1F4 t m = v12_8 0 0 (t * Real.sin m) (-t * Real.cos m) 0 0 0 0 ∧
    ex1F5 β = v12_8 0 0 0 0 (Real.cos β) (Real.sin β) 0 0 ∧
    ex1F6 β = v12_8 0 0 0 0 (-Real.sin β) (Real.cos β) 0 0 ∧
    ex1F7 l = v12_8 0 0 0 0 0 0 (-Real.sin l) (Real.cos l) ∧
    ex1W1 t = v12_8 (-Real.cos t) (Real.sin t) 0 0 0 0 0 0 ∧
    ex1W2 l = v12_8 0 0 0 0 0 0 (-Real.cos l) (-Real.sin l) ∧
    ex1W3 t m = v12_8 (Real.sin t) (Real.cos t) (Real.cos m) (Real.sin m) 0 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [ex1F3_apply, ex1F4_apply, ex1F5_apply, ex1F6_apply,
      ex1F7_apply, ex1W1_apply, ex1W2_apply, ex1W3_apply, v12_8_apply])

private theorem example1_ortho (β : ℝ) (x : Example1Domain) :
    ∀ i j : Fin 8, i ≠ j →
      let b : Fin 8 → V12 := ![ex1F3 (x.1 2) (x.1 3), ex1F4 (x.1 2) (x.1 3), ex1F5 β, ex1F6 β,
        ex1F7 (x.1 5), ex1W1 (x.1 2), ex1W2 (x.1 5), ex1W3 (x.1 2) (x.1 3)]
      indefR12Bilin (b i) (b j) = 0 := by
  have h8 := example1_v12_8 β (x.1 2) (x.1 3) (x.1 5)
  refine pairwise_ortho_of_upper fun i j hij ↦ ?_; rw [vec8_eq]
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    (dsimp only; simp only [h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1,
      h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2]
     rw [indefR12Bilin_v12_8]; first | ring1 | (ring_nf; simp only [Real.cos_sq']; ring1))

/-- Moving-frame data (`OrthogonalSASIData`) for the nonlinear Example 1 immersion
`example1Map α β` on `Example1Domain = {y : V7 | y 2 ≠ 0}` for arbitrary `α, β : ℝ`. -/
@[expose] def example1Data (α β : ℝ) : OrthogonalSASIData Example1Domain where
  α := α
  ι := example1Restrict α β
  hι := example1Restrict_contMDiff α β
  f3 _ := e7 2
  f4 _ := e7 3
  f5 _ := e7 4
  f6 _ := e7 6
  f7 _ := e7 5
  F3 x := ex1F3 (x.1 2) (x.1 3)
  F4 x := ex1F4 (x.1 2) (x.1 3)
  F5 _ := ex1F5 β
  F6 _ := ex1F6 β
  F7 x := ex1F7 (x.1 5)
  W1 x := ex1W1 (x.1 2)
  W2 x := ex1W2 (x.1 5)
  W3 x := ex1W3 (x.1 2) (x.1 3)
  α3 x := (x.1 2)⁻¹
  β3 _ := 1
  α4 x := -(x.1 2 / 2)
  β4 x := x.1 2 / 2
  c5 _ := 1
  hF1 x := example1Restrict_mfderiv α β x 0
  hF2 x := example1Restrict_mfderiv α β x 1
  hF3 x := example1Restrict_mfderiv α β x 2
  hF4 x := example1Restrict_mfderiv α β x 3
  hF5 x := example1Restrict_mfderiv α β x 4
  hF6 x := example1Restrict_mfderiv α β x 6
  hF7 x := example1Restrict_mfderiv α β x 5
  hf_coords _ := by simp [e7_apply]
  h8_coords x i := by
    have h8 := example1_v12_8 β (x.1 2) (x.1 3) (x.1 5); rw [vec8_eq]
    fin_cases i <;> dsimp only <;> simp [h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1,
      h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1, h8.2.2.2.2.2.2.2, v12_8_apply]
  h8_ortho := by exact example1_ortho β
  h8_pos x i := by
    rcases ex1_metric_relations α β (x.1 2) (x.1 3) (x.1 5) with
      ⟨_, _, _, _, _, _, _, _, h3, h4, h5, h6, h7, hw1, hw2, hw3, _, _, _⟩
    fin_cases i
    · change 0 < indefR12Bilin (ex1F3 (x.1 2) (x.1 3)) (ex1F3 (x.1 2) (x.1 3)); linarith
    · change 0 < indefR12Bilin (ex1F4 (x.1 2) (x.1 3)) (ex1F4 (x.1 2) (x.1 3))
      rw [h4]; exact sq_pos_of_ne_zero x.2
    · change 0 < indefR12Bilin (ex1F5 β) (ex1F5 β); linarith
    · change 0 < indefR12Bilin (ex1F6 β) (ex1F6 β); linarith
    · change 0 < indefR12Bilin (ex1F7 (x.1 5)) (ex1F7 (x.1 5)); linarith
    · change 0 < indefR12Bilin (ex1W1 (x.1 2)) (ex1W1 (x.1 2)); linarith
    · change 0 < indefR12Bilin (ex1W2 (x.1 5)) (ex1W2 (x.1 5)); linarith
    · change 0 < indefR12Bilin (ex1W3 (x.1 2) (x.1 3)) (ex1W3 (x.1 2) (x.1 3)); linarith
  hα3_ne x := inv_ne_zero x.2
  hβ3_ne _ := one_ne_zero
  hα4_ne x := neg_ne_zero.mpr (div_ne_zero x.2 two_ne_zero)
  hβ4_ne x := div_ne_zero x.2 two_ne_zero
  hc5_ne _ := one_ne_zero
  hJ_F5 _ := by rw [(ex1_J_relations α β 1 0 0 one_ne_zero).2.1, one_smul]
  hJ_F7 x := (ex1_J_relations α β (x.1 2) (x.1 3) (x.1 5) x.2).2.2.1
  hJ_F3 x := by
    rw [(ex1_J_relations α β (x.1 2) (x.1 3) (x.1 5) x.2).2.2.2.2.1, one_smul, add_comm]
  hJ_F4 x := by
    rw [(ex1_J_relations α β (x.1 2) (x.1 3) (x.1 5) x.2).2.2.2.2.2.1, neg_smul,
      sub_eq_add_neg, add_comm]

theorem example1Data_ι (α β : ℝ) : (example1Data α β).ι = example1Restrict α β := by rfl
theorem example1Data_f3 (α β : ℝ) (x : Example1Domain) : (example1Data α β).f3 x = e7 2 := by rfl
theorem example1Data_f4 (α β : ℝ) (x : Example1Domain) : (example1Data α β).f4 x = e7 3 := by rfl
theorem example1Data_F3 (α β : ℝ) (x : Example1Domain) :
    (example1Data α β).F3 x = ex1F3 (x.1 2) (x.1 3) := by rfl
theorem example1Data_F4 (α β : ℝ) (x : Example1Domain) :
    (example1Data α β).F4 x = ex1F4 (x.1 2) (x.1 3) := by rfl
theorem example1Data_W1 (α β : ℝ) (x : Example1Domain) :
    (example1Data α β).W1 x = ex1W1 (x.1 2) := by rfl
theorem example1Data_W3 (α β : ℝ) (x : Example1Domain) :
    (example1Data α β).W3 x = ex1W3 (x.1 2) (x.1 3) := by rfl
theorem example1Data_α3 (α β : ℝ) (x : Example1Domain) :
    (example1Data α β).α3 x = (x.1 2)⁻¹ := by rfl
theorem example1Data_β3 (α β : ℝ) (x : Example1Domain) :
    (example1Data α β).β3 x = 1 := by rfl

/-- Full nonlinear `LightlikeSubmanifold` structure for Example 1 (`example1Map α β` on
`Example1Domain = {y : ℝ⁷ | y 2 ≠ 0}`) for arbitrary `α, β : ℝ` (`main.tex:485-564`). -/
@[expose] def example1Lightlike (α β : ℝ) :
    PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric
      (example1Restrict α β) :=
  mkOrthogonalLightlike (example1Data α β)

/-- Full nonlinear `SASISubmanifold` instantiation for Example 1 (`example1Map α β` on
`Example1Domain = {y : ℝ⁷ | y 2 ≠ 0}`) for arbitrary `α, β : ℝ` (`main.tex:485-564`). -/
@[expose] def example1SASI (α β : ℝ) :
    SASISubmanifold (example1Lightlike α β) indefR12IsKaehler :=
  mkOrthogonalSASI (example1Data α β)

theorem example1SASI_Dplus_eq (α β : ℝ) (x : Example1Domain) :
    (example1SASI α β).Dplus x =
      Submodule.span ℝ {toT7 x (e7 2)} ⊔ Submodule.span ℝ {toT7 x (e7 3)} := by
  have h := mkOrthogonalSASI_Dplus_eq (example1Data α β) x
  rw [example1Data_f3, example1Data_f4] at h
  exact h

/-- The nonlinear Example 1 submanifold `example1SASI α β` is a **proper** SASI-lightlike
submanifold (`D ≠ 0, D^* ≠ 0, D_0 ≠ 0, D_1 ≠ 0, D_2 ≠ 0, D_3 ≠ 0`) for all `α, β : ℝ`, and
therefore is not screen semi-invariant (`¬ IsSSILightlike`). -/
theorem example1SASI_isProper (α β : ℝ) :
    (example1SASI α β).IsProper ∧
      (∀ x : Example1Domain,
        (example1SASI α β).D x ≠ ⊥ ∧ (example1SASI α β).Dstar x ≠ ⊥ ∧
        (example1SASI α β).D0 x ≠ ⊥ ∧ (example1SASI α β).D1 x ≠ ⊥ ∧
        (example1SASI α β).D2 x ≠ ⊥ ∧ (example1SASI α β).D3 x ≠ ⊥) ∧
      ¬ IsSSILightlike (example1Lightlike α β) indefR12J := by
  have he7_ne : ∀ i : Fin 7, e7 i ≠ 0 := fun i h ↦ by
    have hi := congrFun (congrArg WithLp.ofLp h) i
    simp at hi
  refine ⟨mkOrthogonalSASI_isProper (example1Data α β), ?_, fun hssi ↦ ?_⟩
  · intro x
    have hD : (example1SASI α β).D x ≠ ⊥ := by
      intro hbot
      have hmem : toT7 x (e7 4) ∈ (example1SASI α β).D x := by
        change toT7 x (e7 4) ∈ (mkOrthogonalSASI (example1Data α β)).D x
        rw [mkOrthogonalSASI_D_eq]; exact Submodule.subset_span (Set.mem_insert _ _)
      rw [hbot, Submodule.mem_bot] at hmem
      exact he7_ne 4 hmem
    have hDs : (example1SASI α β).Dstar x ≠ ⊥ := by
      intro hbot
      have hmem : toT7 x (e7 5) ∈ (example1SASI α β).Dstar x := by
        change toT7 x (e7 5) ∈ (mkOrthogonalSASI (example1Data α β)).Dstar x
        rw [mkOrthogonalSASI_Dstar_eq]; exact Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact he7_ne 5 hmem
    have hD0 : (example1SASI α β).D0 x ≠ ⊥ := by
      intro hbot
      have hmem : toT7 x (e7 2) ∈ (example1SASI α β).D0 x := by
        change toT7 x (e7 2) ∈ (mkOrthogonalSASI (example1Data α β)).D0 x
        rw [mkOrthogonalSASI_D0_eq]; exact Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact he7_ne 2 hmem
    have hD1 : (example1SASI α β).D1 x ≠ ⊥ := by
      intro hbot
      have hmem : toT7 x (e7 3) ∈ (example1SASI α β).D1 x := by
        change toT7 x (e7 3) ∈ (mkOrthogonalSASI (example1Data α β)).D1 x
        rw [mkOrthogonalSASI_D1_eq]; exact Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      exact he7_ne 3 hmem
    have hD2 : (example1SASI α β).D2 x ≠ ⊥ := by
      intro hbot
      have hmem : v12ToTangentV12 (example1Restrict α β x) (ex1W1 (x.1 2)) ∈
          (example1SASI α β).D2 x := by
        change v12ToTangentV12 ((example1Data α β).ι x) ((example1Data α β).W1 x) ∈
          (mkOrthogonalSASI (example1Data α β)).D2 x
        rw [mkOrthogonalSASI_D2_eq]; exact Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      have hpos := (example1Data α β).h8_pos x 5
      change 0 < indefR12Bilin (ex1W1 (x.1 2)) (ex1W1 (x.1 2)) at hpos
      have hw0 : ex1W1 (x.1 2) = 0 := hmem
      rw [hw0, map_zero] at hpos
      exact lt_irrefl 0 hpos
    have hD3 : (example1SASI α β).D3 x ≠ ⊥ := by
      intro hbot
      have hmem : v12ToTangentV12 (example1Restrict α β x) (ex1W3 (x.1 2) (x.1 3)) ∈
          (example1SASI α β).D3 x := by
        change v12ToTangentV12 ((example1Data α β).ι x) ((example1Data α β).W3 x) ∈
          (mkOrthogonalSASI (example1Data α β)).D3 x
        rw [mkOrthogonalSASI_D3_eq]; exact Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hmem
      have hpos := (example1Data α β).h8_pos x 7
      change 0 < indefR12Bilin (ex1W3 (x.1 2) (x.1 3)) (ex1W3 (x.1 2) (x.1 3)) at hpos
      have hw0 : ex1W3 (x.1 2) (x.1 3) = 0 := hmem
      rw [hw0, map_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hD, hDs, hD0, hD1, hD2, hD3⟩
  · let y₀ : Example1Domain :=
      ⟨(WithLp.equiv 2 (Fin 7 → ℝ)).symm ![0, 0, Real.pi / 2, 0, 0, 0, 0],
        show (!₂[0, 0, Real.pi / 2, 0, 0, 0, 0] : V7) 2 ≠ 0 from by simp [Real.pi_ne_zero]⟩
    have hinv := ((example1SASI α β).isSSILightlike_iff_Dplus_invariant).mp hssi
    have hmem : toT7 y₀ (e7 2) ∈ (example1SASI α β).Dplus y₀ := by
      change toT7 y₀ (e7 2) ∈ (mkOrthogonalSASI (example1Data α β)).Dplus y₀
      rw [mkOrthogonalSASI_Dplus_eq]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    obtain ⟨w, _, hJw⟩ := hinv y₀ hmem
    have hproj : ((example1Lightlike α β).screenTransvProj y₀
        (indefR12J (example1Restrict α β y₀)
          (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Restrict α β) y₀ (toT7 y₀ (e7 2)))) :
        TangentSpace 𝓘(ℝ, V12) (example1Restrict α β y₀)) = 0 := by
      rw [hJw, (example1Lightlike α β).screenTransvProj_mfderiv]
    have htr : ((example1Lightlike α β).screenTransvProj y₀
        (indefR12J (example1Restrict α β y₀)
          (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Restrict α β) y₀ (toT7 y₀ (e7 2)))) :
        TangentSpace 𝓘(ℝ, V12) (example1Restrict α β y₀)) =
        v12ToTangentV12 (example1Restrict α β y₀) (ex1W1 (y₀.1 2)) := by
      have htj := mkOrthogonalSASI_transvJ_f3 (example1Data α β) y₀
      rw [SASISubmanifold.transvJ_apply] at htj
      change ((example1Lightlike α β).screenTransvProj y₀
          (indefR12J (example1Restrict α β y₀)
            (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (example1Restrict α β) y₀ (toT7 y₀ (e7 2)))) :
          TangentSpace 𝓘(ℝ, V12) (example1Restrict α β y₀)) =
          v12ToTangentV12 (example1Restrict α β y₀) ((1 : ℝ) • ex1W1 (y₀.1 2)) at htj
      simpa [one_smul] using htj
    rw [htr] at hproj
    have hpos := (example1Data α β).h8_pos y₀ 5
    change 0 < indefR12Bilin (ex1W1 (y₀.1 2)) (ex1W1 (y₀.1 2)) at hpos
    have hw0 : ex1W1 (y₀.1 2) = 0 := hproj
    rw [hw0, map_zero] at hpos
    exact lt_irrefl 0 hpos

end Papers.arxiv_2210_04509
