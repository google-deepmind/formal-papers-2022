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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Curved SASI-Lightlike Submanifold Witness Builder for Theorem 5(i) `D^l` Necessity

This module constructs the smooth proper `SASISubmanifold` structure on the immersion
`ι(u, v, t, m, n, w, l) = (u, v, (u + 1) sin t, v sin t, t, m, n, w, l, 0, (u + 1) cos t,
v cos t)` over `dlDomain = {y : ℝ⁷ | 0 < (y 0 + 1)^2 + y 1^2}` into `(ℝ¹²₂, \bar{ρ}, \bar{J})`,
used in `CurvedCounterexamples.lean` (`erratum_theorem5_Dl_necessity`) to show that
`D^l(U, w Z) = D^l(Z, w U)` and `h^l(Z, T U) = h^l(U, T Z)` are not necessary for integrability
of `D''` in Theorem 5(i) (`main.tex:744-755`).
-/

public section

open Bundle FiberBundle Function Module Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2210_04509

/-- Open domain `{y : V7 | 0 < (y 0 + 1)^2 + y 1^2}` for the `D^l`-necessity witness. -/
@[expose] noncomputable def dlDomain : TopologicalSpace.Opens V7 where
  carrier := {y : V7 | 0 < (y 0 + 1) ^ 2 + y 1 ^ 2}
  is_open' := isOpen_lt continuous_const
    ((((proj7 0).continuous.add continuous_const).pow 2).add ((proj7 1).continuous.pow 2))

/-- Origin `(0 : V7)` inside `dlDomain`. -/
@[expose] noncomputable def dlZero : dlDomain := ⟨0, by simp [dlDomain]⟩

/-- Ambient extension of the Theorem 5(i) `D^l`-necessity immersion to `V7 → V12`. -/
@[expose] noncomputable def dlMapExt (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![y 0, y 1, (y 0 + 1) * Real.sin (y 2), y 1 * Real.sin (y 2),
      y 2, y 3, y 4, y 5, y 6, 0,
      (y 0 + 1) * Real.cos (y 2), y 1 * Real.cos (y 2)]

/-- Smooth immersion on `dlDomain` into `ℝ¹²₂`. -/
@[expose] noncomputable def dlMap (y : dlDomain) : V12 := dlMapExt y.1

@[expose] noncomputable def dlF1 (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![1, 0, Real.sin (y 2), 0, 0, 0, 0, 0, 0, 0, Real.cos (y 2), 0]
@[expose] noncomputable def dlF2 (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![0, 1, 0, Real.sin (y 2), 0, 0, 0, 0, 0, 0, 0, Real.cos (y 2)]
@[expose] noncomputable def dlN1 (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![-(1 / 2), 0, Real.sin (y 2) / 2, 0, 0, 0, 0, 0, 0, 0, Real.cos (y 2) / 2, 0]
@[expose] noncomputable def dlN2 (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![0, -(1 / 2), 0, Real.sin (y 2) / 2, 0, 0, 0, 0, 0, 0, 0, Real.cos (y 2) / 2]
@[expose] noncomputable def dlF3 (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![0, 0, (y 0 + 1) * Real.cos (y 2), y 1 * Real.cos (y 2), 1, 0, 0, 0, 0, 0,
      -(y 0 + 1) * Real.sin (y 2), -y 1 * Real.sin (y 2)]
@[expose] noncomputable def dlF4 : V12 := e12 5
@[expose] noncomputable def dlF5 : V12 := e12 6
@[expose] noncomputable def dlF6 : V12 := e12 7
@[expose] noncomputable def dlF7 : V12 := e12 8
@[expose] noncomputable def dlW1 (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![0, 0, -y 1 * Real.cos (y 2), (y 0 + 1) * Real.cos (y 2), 0, 0, 0, 0, 0, 0,
      y 1 * Real.sin (y 2), -(y 0 + 1) * Real.sin (y 2)]
@[expose] noncomputable def dlW2 : V12 := e12 9
@[expose] noncomputable def dlW3 (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![0, 0, (y 0 + 1) * Real.cos (y 2), y 1 * Real.cos (y 2),
      -((y 0 + 1) ^ 2 + y 1 ^ 2), 0, 0, 0, 0, 0,
      -(y 0 + 1) * Real.sin (y 2), -y 1 * Real.sin (y 2)]

@[expose] noncomputable def dlFrame8 (y : V7) : Fin 8 → V12 :=
  ![dlF3 y, dlF4, dlF5, dlF6, dlF7, dlW1 y, dlW2, dlW3 y]

private noncomputable def dlFrame5 : Fin 5 → V7 :=
  ![e7 2, e7 3, e7 4, e7 5, e7 6]

theorem dlMap_contMDiff : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ dlMap := by
  have hExt : ContMDiff 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ dlMapExt := by
    refine contMDiff_v12_of_coords fun i ↦ ?_
    fin_cases i
    · exact contDiff_coord7 0
    · exact contDiff_coord7 1
    · exact ((contDiff_coord7 0).add contDiff_const).mul (contDiff_coord7 2).sin
    · exact (contDiff_coord7 1).mul (contDiff_coord7 2).sin
    · exact contDiff_coord7 2
    · exact contDiff_coord7 3
    · exact contDiff_coord7 4
    · exact contDiff_coord7 5
    · exact contDiff_coord7 6
    · exact contDiff_const
    · exact ((contDiff_coord7 0).add contDiff_const).mul (contDiff_coord7 2).cos
    · exact (contDiff_coord7 1).mul (contDiff_coord7 2).cos
  exact hExt.comp contMDiff_subtype_val

theorem dlMap_mfderiv (y : dlDomain) (k : Fin 7) :
    tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap y (toT7 y (e7 k))) =
      ![dlF1 y.1, dlF2 y.1, dlF3 y.1, dlF4, dlF5, dlF6, dlF7] k := by
  have hd : ∀ i : Fin 12, HasFDerivAt (fun z : V7 ↦ dlMapExt z i)
      (![proj7 0, proj7 1,
        Real.sin (y.1 2) • proj7 0 + ((y.1 0 + 1) * Real.cos (y.1 2)) • proj7 2,
        Real.sin (y.1 2) • proj7 1 + (y.1 1 * Real.cos (y.1 2)) • proj7 2,
        proj7 2, proj7 3, proj7 4, proj7 5, proj7 6, 0,
        Real.cos (y.1 2) • proj7 0 + (-(y.1 0 + 1) * Real.sin (y.1 2)) • proj7 2,
        Real.cos (y.1 2) • proj7 1 + (-y.1 1 * Real.sin (y.1 2)) • proj7 2] i) y.1 := by
    intro i; fin_cases i
    · exact hasFDerivAt_coord7 0 y.1
    · exact hasFDerivAt_coord7 1 y.1
    · exact (((hasFDerivAt_coord7 0 y.1).add (hasFDerivAt_const (1 : ℝ) y.1)).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 2 y.1))).congr_fderiv
        (by ext v; simp [proj7_apply]; ring)
    · exact ((hasFDerivAt_coord7 1 y.1).mul
        (HasFDerivAt.sin (hasFDerivAt_coord7 2 y.1))).congr_fderiv
        (by ext v; simp [proj7_apply]; ring)
    · exact hasFDerivAt_coord7 2 y.1
    · exact hasFDerivAt_coord7 3 y.1
    · exact hasFDerivAt_coord7 4 y.1
    · exact hasFDerivAt_coord7 5 y.1
    · exact hasFDerivAt_coord7 6 y.1
    · exact hasFDerivAt_const (0 : ℝ) y.1
    · exact (((hasFDerivAt_coord7 0 y.1).add (hasFDerivAt_const (1 : ℝ) y.1)).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 2 y.1))).congr_fderiv
        (by ext v; simp [proj7_apply]; ring)
    · exact ((hasFDerivAt_coord7 1 y.1).mul
        (HasFDerivAt.cos (hasFDerivAt_coord7 2 y.1))).congr_fderiv
        (by ext v; simp [proj7_apply]; ring)
  change tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) (dlMapExt ∘ Subtype.val) y (toT7 y (e7 k))) = _
  rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  change tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMapExt y.1 (toT7 y.1 (e7 k))) = _
  rw [mfderiv_v12_of_coords hd]
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [dlF1, dlF2, dlF3, dlF4, dlF5, dlF6, dlF7, proj7_apply, e7_apply]

private theorem dl_bilin_rad_ltr (x : V7) :
    indefR12Bilin (dlF1 x) (dlF1 x) = 0 ∧ indefR12Bilin (dlF1 x) (dlF2 x) = 0 ∧
    indefR12Bilin (dlF2 x) (dlF1 x) = 0 ∧ indefR12Bilin (dlF2 x) (dlF2 x) = 0 ∧
    indefR12Bilin (dlN1 x) (dlF1 x) = 1 ∧ indefR12Bilin (dlN1 x) (dlF2 x) = 0 ∧
    indefR12Bilin (dlN2 x) (dlF1 x) = 0 ∧ indefR12Bilin (dlN2 x) (dlF2 x) = 1 ∧
    indefR12Bilin (dlN1 x) (dlN1 x) = 0 ∧ indefR12Bilin (dlN1 x) (dlN2 x) = 0 ∧
    indefR12Bilin (dlN2 x) (dlN1 x) = 0 ∧ indefR12Bilin (dlN2 x) (dlN2 x) = 0 := by
  have h := Real.cos_sq_add_sin_sq (x 2)
  have hLp : ∀ (f : Fin 12 → ℝ) (i : Fin 12),
      ((WithLp.equiv 2 (Fin 12 → ℝ)).symm f).ofLp i = f i := fun _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [indefR12Bilin_apply, dlF1, dlF2, dlN1, dlN2, hLp, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
      first | ring1 | linear_combination h | linear_combination (1 / 2 : ℝ) * h |
        linear_combination (1 / 4 : ℝ) * h)

private theorem dl_bilin_frame8_rad_ltr (x : V7) (i : Fin 8) :
    indefR12Bilin (dlFrame8 x i) (dlF1 x) = 0 ∧
    indefR12Bilin (dlFrame8 x i) (dlF2 x) = 0 ∧
    indefR12Bilin (dlFrame8 x i) (dlN1 x) = 0 ∧
    indefR12Bilin (dlFrame8 x i) (dlN2 x) = 0 := by
  fin_cases i <;>
    (refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [dlFrame8, dlF3, dlF4, dlF5, dlF6, dlF7, dlW1, dlW2, dlW3, dlF1, dlF2, dlN1, dlN2] <;>
      ring)

private theorem dl_frame8_ortho (x : V7) :
    ∀ i j : Fin 8, i ≠ j → indefR12Bilin (dlFrame8 x i) (dlFrame8 x j) = 0 := by
  have h := Real.cos_sq_add_sin_sq (x 2)
  refine pairwise_ortho_of_upper fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    (simp [dlFrame8, indefR12Bilin_apply, dlF3, dlF4, dlF5, dlF6, dlF7, dlW1, dlW2, dlW3];
      try ring1)
  linear_combination ((x 0 + 1) ^ 2 + x 1 ^ 2) * h

private theorem dl_frame8_pos (x : dlDomain) (i : Fin 8) :
    0 < indefR12Bilin (dlFrame8 x.1 i) (dlFrame8 x.1 i) := by
  have hx : 0 < (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 := x.2
  have h := Real.cos_sq_add_sin_sq (x.1 2)
  fin_cases i
  · have heq : indefR12Bilin (dlFrame8 x.1 0) (dlFrame8 x.1 0) =
        (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1 := by
      simp [dlFrame8, indefR12Bilin_apply, dlF3]
      linear_combination ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) * h
    change 0 < indefR12Bilin (dlFrame8 x.1 0) (dlFrame8 x.1 0); rw [heq]; linarith
  · simp [dlFrame8, dlF4, indefR12Bilin_apply]
  · simp [dlFrame8, dlF5, indefR12Bilin_apply]
  · simp [dlFrame8, dlF6, indefR12Bilin_apply]
  · simp [dlFrame8, dlF7, indefR12Bilin_apply]
  · have heq : indefR12Bilin (dlFrame8 x.1 5) (dlFrame8 x.1 5) =
        (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 := by
      simp [dlFrame8, indefR12Bilin_apply, dlW1]
      linear_combination ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) * h
    change 0 < indefR12Bilin (dlFrame8 x.1 5) (dlFrame8 x.1 5); rw [heq]; exact hx
  · simp [dlFrame8, dlW2, indefR12Bilin_apply]
  · have heq : indefR12Bilin (dlFrame8 x.1 7) (dlFrame8 x.1 7) =
        ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) * ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1) := by
      simp [dlFrame8, indefR12Bilin_apply, dlW3]
      linear_combination ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) * h
    change 0 < indefR12Bilin (dlFrame8 x.1 7) (dlFrame8 x.1 7)
    rw [heq]; exact mul_pos hx (by linarith)

private theorem dl_bilin_eval (x : dlDomain) (a0 a1 b0 b1 : ℝ) (c : Fin 8 → ℝ) :
    let z := a0 • dlF1 x.1 + a1 • dlF2 x.1 + (b0 • dlN1 x.1 + b1 • dlN2 x.1) +
      ∑ i : Fin 8, c i • dlFrame8 x.1 i
    indefR12Bilin z (dlF1 x.1) = b0 ∧ indefR12Bilin z (dlF2 x.1) = b1 ∧
      indefR12Bilin z (dlN1 x.1) = a0 ∧ indefR12Bilin z (dlN2 x.1) = a1 ∧
      ∀ j : Fin 8, indefR12Bilin z (dlFrame8 x.1 j) =
        c j * indefR12Bilin (dlFrame8 x.1 j) (dlFrame8 x.1 j) := by
  have hr := dl_bilin_rad_ltr x.1
  have hsum : ∀ (w : V12) (hw : ∀ i : Fin 8, indefR12Bilin (dlFrame8 x.1 i) w = 0),
      indefR12Bilin (∑ i : Fin 8, c i • dlFrame8 x.1 i) w = 0 := fun w hw ↦ by
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, smul_apply, hw i, smul_zero]
  refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hr.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2.1,
      hsum _ (fun i ↦ (dl_bilin_frame8_rad_ltr x.1 i).1)]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hr.2.1, hr.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
      hsum _ (fun i ↦ (dl_bilin_frame8_rad_ltr x.1 i).2.1)]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      indefR12Bilin_symm (dlF1 _) (dlN1 _), indefR12Bilin_symm (dlF2 _) (dlN1 _),
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1,
      hsum _ (fun i ↦ (dl_bilin_frame8_rad_ltr x.1 i).2.2.1)]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      indefR12Bilin_symm (dlF1 _) (dlN2 _), indefR12Bilin_symm (dlF2 _) (dlN2 _),
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2,
      hsum _ (fun i ↦ (dl_bilin_frame8_rad_ltr x.1 i).2.2.2)]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      indefR12Bilin_symm (dlF1 _) _, indefR12Bilin_symm (dlF2 _) _,
      indefR12Bilin_symm (dlN1 _) _, indefR12Bilin_symm (dlN2 _) _,
      (dl_bilin_frame8_rad_ltr x.1 j).1, (dl_bilin_frame8_rad_ltr x.1 j).2.1,
      (dl_bilin_frame8_rad_ltr x.1 j).2.2.1, (dl_bilin_frame8_rad_ltr x.1 j).2.2.2,
      mul_zero, add_zero, zero_add]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single j
      (fun i _ hij ↦ by rw [map_smul, smul_apply, dl_frame8_ortho x.1 i j hij, smul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [smul_apply, smul_eq_mul]

private theorem dl_decomp (x : dlDomain) (z : V12) :
    ∃ (a0 a1 b0 b1 : ℝ) (c : Fin 8 → ℝ),
      z = a0 • dlF1 x.1 + a1 • dlF2 x.1 + (b0 • dlN1 x.1 + b1 • dlN2 x.1) +
        ∑ i : Fin 8, c i • dlFrame8 x.1 i := by
  let a0 := indefR12Bilin z (dlN1 x.1)
  let a1 := indefR12Bilin z (dlN2 x.1)
  let b0 := indefR12Bilin z (dlF1 x.1)
  let b1 := indefR12Bilin z (dlF2 x.1)
  let c : Fin 8 → ℝ := fun i ↦
    indefR12Bilin z (dlFrame8 x.1 i) / indefR12Bilin (dlFrame8 x.1 i) (dlFrame8 x.1 i)
  refine ⟨a0, a1, b0, b1, c, ?_⟩
  let w : V12 := z - (a0 • dlF1 x.1 + a1 • dlF2 x.1 + (b0 • dlN1 x.1 + b1 • dlN2 x.1) +
    ∑ i : Fin 8, c i • dlFrame8 x.1 i)
  have hev := dl_bilin_eval x a0 a1 b0 b1 c
  have hwF1 : indefR12Bilin w (dlF1 x.1) = 0 := by
    dsimp only [w]; rw [map_sub, sub_apply, hev.1, sub_self]
  have hwF2 : indefR12Bilin w (dlF2 x.1) = 0 := by
    dsimp only [w]; rw [map_sub, sub_apply, hev.2.1, sub_self]
  have hwN1 : indefR12Bilin w (dlN1 x.1) = 0 := by
    dsimp only [w]; rw [map_sub, sub_apply, hev.2.2.1, sub_self]
  have hwN2 : indefR12Bilin w (dlN2 x.1) = 0 := by
    dsimp only [w]; rw [map_sub, sub_apply, hev.2.2.2.1, sub_self]
  have hw8 : ∀ j : Fin 8, indefR12Bilin w (dlFrame8 x.1 j) = 0 := fun j ↦ by
    dsimp only [w]; rw [map_sub, sub_apply, hev.2.2.2.2 j,
      div_mul_cancel₀ _ (ne_of_gt (dl_frame8_pos x j)), sub_self]
  have hw0 : w 0 = 0 := by
    have h := sub_eq_zero.mpr (by rw [hwF1, hwN1]; ring :
      indefR12Bilin w (dlF1 x.1) = 2 * indefR12Bilin w (dlN1 x.1))
    simp [indefR12Bilin_apply, dlF1, dlN1] at h; linarith
  have hw1 : w 1 = 0 := by
    have h := sub_eq_zero.mpr (by rw [hwF2, hwN2]; ring :
      indefR12Bilin w (dlF2 x.1) = 2 * indefR12Bilin w (dlN2 x.1))
    simp [indefR12Bilin_apply, dlF2, dlN2] at h; linarith
  have hw5 : w 5 = 0 := by simpa [dlFrame8, dlF4] using hw8 1
  have hw6 : w 6 = 0 := by simpa [dlFrame8, dlF5] using hw8 2
  have hw7 : w 7 = 0 := by simpa [dlFrame8, dlF6] using hw8 3
  have hw8c : w 8 = 0 := by simpa [dlFrame8, dlF7] using hw8 4
  have hw9 : w 9 = 0 := by simpa [dlFrame8, dlW2] using hw8 6
  have hx : 0 < (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 := x.2
  have hw4 : w 4 = 0 := by
    have ha : indefR12Bilin w (dlFrame8 x.1 0) = 0 := hw8 0
    have hb : indefR12Bilin w (dlFrame8 x.1 7) = 0 := hw8 7
    have h4 : (1 + (x.1 0 + 1) ^ 2 + x.1 1 ^ 2) * w 4 = 0 := by
      have ha' : -w 0 * 0 - w 1 * 0 + w 2 * ((x.1 0 + 1) * Real.cos (x.1 2)) +
          w 3 * (x.1 1 * Real.cos (x.1 2)) + w 4 * 1 + w 5 * 0 + w 6 * 0 + w 7 * 0 +
          w 8 * 0 + w 9 * 0 + w 10 * (-(x.1 0 + 1) * Real.sin (x.1 2)) +
          w 11 * (-x.1 1 * Real.sin (x.1 2)) = 0 := by
        simpa [dlFrame8, indefR12Bilin_apply, dlF3] using ha
      have hb' : -w 0 * 0 - w 1 * 0 + w 2 * ((x.1 0 + 1) * Real.cos (x.1 2)) +
          w 3 * (x.1 1 * Real.cos (x.1 2)) + w 4 * (-((x.1 0 + 1) ^ 2 + x.1 1 ^ 2)) +
          w 5 * 0 + w 6 * 0 + w 7 * 0 + w 8 * 0 + w 9 * 0 +
          w 10 * (-(x.1 0 + 1) * Real.sin (x.1 2)) +
          w 11 * (-x.1 1 * Real.sin (x.1 2)) = 0 := by
        simpa [dlFrame8, indefR12Bilin_apply, dlW3] using hb
      linear_combination ha' - hb'
    exact (mul_eq_zero.mp h4).resolve_left (by linarith)
  have h1 : Real.sin (x.1 2) * w 2 + Real.cos (x.1 2) * w 10 = 0 := by
    have h := hwF1
    simp [indefR12Bilin_apply, dlF1, hw0] at h
    linear_combination h
  have h2 : Real.sin (x.1 2) * w 3 + Real.cos (x.1 2) * w 11 = 0 := by
    have h := hwF2
    simp [indefR12Bilin_apply, dlF2, hw1] at h
    linear_combination h
  have h3 : (x.1 0 + 1) * (Real.cos (x.1 2) * w 2 - Real.sin (x.1 2) * w 10) +
      x.1 1 * (Real.cos (x.1 2) * w 3 - Real.sin (x.1 2) * w 11) = 0 := by
    have h := hw8 0
    simp [dlFrame8, indefR12Bilin_apply, dlF3, hw4] at h
    linear_combination h
  have h4 : -x.1 1 * (Real.cos (x.1 2) * w 2 - Real.sin (x.1 2) * w 10) +
      (x.1 0 + 1) * (Real.cos (x.1 2) * w 3 - Real.sin (x.1 2) * w 11) = 0 := by
    have h := hw8 5
    simp [dlFrame8, indefR12Bilin_apply, dlW1] at h
    linear_combination h
  have hp : Real.cos (x.1 2) * w 2 - Real.sin (x.1 2) * w 10 = 0 := by
    have hmul : ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) *
        (Real.cos (x.1 2) * w 2 - Real.sin (x.1 2) * w 10) = 0 := by
      linear_combination (x.1 0 + 1) * h3 - x.1 1 * h4
    exact (mul_eq_zero.mp hmul).resolve_left hx.ne'
  have hq : Real.cos (x.1 2) * w 3 - Real.sin (x.1 2) * w 11 = 0 := by
    have hmul : ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) *
        (Real.cos (x.1 2) * w 3 - Real.sin (x.1 2) * w 11) = 0 := by
      linear_combination x.1 1 * h3 + (x.1 0 + 1) * h4
    exact (mul_eq_zero.mp hmul).resolve_left hx.ne'
  have hcs := Real.cos_sq_add_sin_sq (x.1 2)
  have hw2 : w 2 = 0 := by
    linear_combination Real.sin (x.1 2) * h1 + Real.cos (x.1 2) * hp - w 2 * hcs
  have hw10 : w 10 = 0 := by
    linear_combination Real.cos (x.1 2) * h1 - Real.sin (x.1 2) * hp - w 10 * hcs
  have hw3 : w 3 = 0 := by
    linear_combination Real.sin (x.1 2) * h2 + Real.cos (x.1 2) * hq - w 3 * hcs
  have hw11 : w 11 = 0 := by
    linear_combination Real.cos (x.1 2) * h2 - Real.sin (x.1 2) * hq - w 11 * hcs
  have hw_zero : w = 0 := by
    ext i; fin_cases i <;> first
      | exact hw0 | exact hw1 | exact hw2 | exact hw3 | exact hw4 | exact hw5
      | exact hw6 | exact hw7 | exact hw8c | exact hw9 | exact hw10 | exact hw11
  exact sub_eq_zero.mp hw_zero

@[expose] noncomputable def dlPush (x : dlDomain) (v : TangentSpace 𝓘(ℝ, V7) x) : V12 :=
  tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x v)

theorem dlPush_add (x : dlDomain) (u v : TangentSpace 𝓘(ℝ, V7) x) :
    dlPush x (u + v) = dlPush x u + dlPush x v := map_add _ u v

theorem dlPush_smul (x : dlDomain) (c : ℝ) (u : TangentSpace 𝓘(ℝ, V7) x) :
    dlPush x (c • u) = c • dlPush x u := map_smul _ c u

theorem dlPush_e7 (x : dlDomain) (k : Fin 7) :
    dlPush x (toT7 x (e7 k)) = ![dlF1 x.1, dlF2 x.1, dlF3 x.1, dlF4, dlF5, dlF6, dlF7] k :=
  dlMap_mfderiv x k

private theorem dlPush_eq (x : dlDomain) (v : TangentSpace 𝓘(ℝ, V7) x) :
    dlPush x v =
      ofT7 v 0 • dlF1 x.1 + ofT7 v 1 • dlF2 x.1 +
      (ofT7 v 2 • dlFrame8 x.1 0 + ofT7 v 3 • dlFrame8 x.1 1 + ofT7 v 4 • dlFrame8 x.1 2 +
        ofT7 v 5 • dlFrame8 x.1 3 + ofT7 v 6 • dlFrame8 x.1 4) := by
  have hv : v = ∑ k : Fin 7, ofT7 v k • toT7 x (e7 k) := by
    change ofT7 v = ∑ k : Fin 7, ofT7 v k • e7 k
    ext j; simp [Finset.sum_apply, e7_apply]
  conv_lhs => rw [hv]
  dsimp only [dlPush]; rw [map_sum, Fin.sum_univ_seven]
  change tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (ofT7 v 0 • toT7 x (e7 0))) +
    tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (ofT7 v 1 • toT7 x (e7 1))) +
    tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (ofT7 v 2 • toT7 x (e7 2))) +
    tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (ofT7 v 3 • toT7 x (e7 3))) +
    tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (ofT7 v 4 • toT7 x (e7 4))) +
    tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (ofT7 v 5 • toT7 x (e7 5))) +
    tangentV12ToV12 (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (ofT7 v 6 • toT7 x (e7 6))) = _
  change dlPush x (ofT7 v 0 • toT7 x (e7 0)) + dlPush x (ofT7 v 1 • toT7 x (e7 1)) +
    dlPush x (ofT7 v 2 • toT7 x (e7 2)) + dlPush x (ofT7 v 3 • toT7 x (e7 3)) +
    dlPush x (ofT7 v 4 • toT7 x (e7 4)) + dlPush x (ofT7 v 5 • toT7 x (e7 5)) +
    dlPush x (ofT7 v 6 • toT7 x (e7 6)) = _
  simp only [dlPush_smul, dlPush_e7]; dsimp only [dlFrame8]; abel

private theorem dl_decomp_unique (x : dlDomain) (a0 a1 b0 b1 : ℝ) (c : Fin 8 → ℝ)
    (h : a0 • dlF1 x.1 + a1 • dlF2 x.1 + (b0 • dlN1 x.1 + b1 • dlN2 x.1) +
      ∑ i : Fin 8, c i • dlFrame8 x.1 i = 0) :
    a0 = 0 ∧ a1 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ ∀ i : Fin 8, c i = 0 := by
  have hev := dl_bilin_eval x a0 a1 b0 b1 c
  dsimp only at hev; rw [h, map_zero] at hev; simp only [zero_apply] at hev
  refine ⟨hev.2.2.1.symm, hev.2.2.2.1.symm, hev.1.symm, hev.2.1.symm, fun j ↦ ?_⟩
  exact (mul_eq_zero.mp (hev.2.2.2.2 j).symm).resolve_right (ne_of_gt (dl_frame8_pos x j))

private theorem dlPush_inj (x : dlDomain) :
    Function.Injective (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x) := by
  intro u v huv
  have h0 : dlPush x (u - v) = 0 := by
    dsimp only [dlPush]; rw [map_sub, huv, sub_self]; rfl
  let c : Fin 8 → ℝ := ![ofT7 (u - v) 2, ofT7 (u - v) 3, ofT7 (u - v) 4,
    ofT7 (u - v) 5, ofT7 (u - v) 6, 0, 0, 0]
  have hsum : ofT7 (u - v) 0 • dlF1 x.1 + ofT7 (u - v) 1 • dlF2 x.1 +
      ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) + ∑ i : Fin 8, c i • dlFrame8 x.1 i = 0 := by
    rw [Fin.sum_univ_eight]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]
    rw [← dlPush_eq x (u - v), h0]
  have hu := dl_decomp_unique x (ofT7 (u - v) 0) (ofT7 (u - v) 1) 0 0 c hsum
  have hov : ofT7 (u - v) = 0 := by
    ext i; fin_cases i
    · exact hu.1
    · exact hu.2.1
    · exact hu.2.2.2.2 0
    · exact hu.2.2.2.2 1
    · exact hu.2.2.2.2 2
    · exact hu.2.2.2.2 3
    · exact hu.2.2.2.2 4
  exact sub_eq_zero.mp (by rw [← toT7_ofT7 (u - v), hov]; rfl)

@[expose] noncomputable def dlRad (x : dlDomain) : Submodule ℝ (TangentSpace 𝓘(ℝ, V7) x) :=
  Submodule.span ℝ {toT7 x (e7 0), toT7 x (e7 1)}

@[expose] noncomputable def dlScreen (x : dlDomain) : Submodule ℝ (TangentSpace 𝓘(ℝ, V7) x) :=
  Submodule.span ℝ {toT7 x (e7 4), toT7 x (e7 5)} ⊔
    Submodule.span ℝ {toT7 x (e7 6)} ⊔
    (Submodule.span ℝ {toT7 x (e7 2)} ⊔ Submodule.span ℝ {toT7 x (e7 3)})

@[expose] noncomputable def dlLtr (x : dlDomain) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, V12) (dlMap x)) :=
  Submodule.span ℝ {v12ToTangentV12 (dlMap x) (dlN1 x.1), v12ToTangentV12 (dlMap x) (dlN2 x.1)}

@[expose] noncomputable def dlScreenTransv (x : dlDomain) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, V12) (dlMap x)) :=
  Submodule.span ℝ {v12ToTangentV12 (dlMap x) dlW2} ⊔
    (Submodule.span ℝ {v12ToTangentV12 (dlMap x) (dlW1 x.1)} ⊔
      Submodule.span ℝ {v12ToTangentV12 (dlMap x) (dlW3 x.1)})

private theorem dl_mem_rad_iff (x : dlDomain) (v : TangentSpace 𝓘(ℝ, V7) x) :
    v ∈ dlRad x ↔ ∃ a b : ℝ, a • toT7 x (e7 0) + b • toT7 x (e7 1) = v :=
  Submodule.mem_span_pair

private theorem dl_mem_ltr_iff (x : dlDomain) (N : TangentSpace 𝓘(ℝ, V12) (dlMap x)) :
    N ∈ dlLtr x ↔
      ∃ a b : ℝ,
        a • v12ToTangentV12 (dlMap x) (dlN1 x.1) + b • v12ToTangentV12 (dlMap x) (dlN2 x.1) = N :=
  Submodule.mem_span_pair

private theorem dl_mem_screen_iff (x : dlDomain) (v : TangentSpace 𝓘(ℝ, V7) x) :
    v ∈ dlScreen x ↔ ofT7 v 0 = 0 ∧ ofT7 v 1 = 0 := by
  constructor
  · intro hv
    rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
    rcases Submodule.mem_sup.mp ha with ⟨a1, ha1, a2, ha2, rfl⟩
    rw [Submodule.mem_span_pair] at ha1; rcases ha1 with ⟨c4, c5, rfl⟩
    rw [Submodule.mem_span_singleton] at ha2; rcases ha2 with ⟨c6, rfl⟩
    rcases Submodule.mem_sup.mp hb with ⟨b1, hb1, b2, hb2, rfl⟩
    rw [Submodule.mem_span_singleton] at hb1 hb2
    rcases hb1 with ⟨c2, rfl⟩; rcases hb2 with ⟨c3, rfl⟩
    have hv0 : ofT7 ((c4 • toT7 x (e7 4) + c5 • toT7 x (e7 5)) + c6 • toT7 x (e7 6) +
        (c2 • toT7 x (e7 2) + c3 • toT7 x (e7 3))) =
        c4 • e7 4 + c5 • e7 5 + c6 • e7 6 + (c2 • e7 2 + c3 • e7 3) := rfl
    refine ⟨?_, ?_⟩ <;>
      simp only [hv0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e7_apply] <;> norm_num
  · rintro ⟨h0, h1⟩
    have hv : v = (ofT7 v 4 • toT7 x (e7 4) + ofT7 v 5 • toT7 x (e7 5)) +
        ofT7 v 6 • toT7 x (e7 6) +
        (ofT7 v 2 • toT7 x (e7 2) + ofT7 v 3 • toT7 x (e7 3)) := by
      have h0' : (ofT7 v) 0 = 0 := h0
      have h1' : (ofT7 v) 1 = 0 := h1
      change ofT7 v = (ofT7 v 4 • e7 4 + ofT7 v 5 • e7 5) + ofT7 v 6 • e7 6 +
        (ofT7 v 2 • e7 2 + ofT7 v 3 • e7 3)
      ext i; fin_cases i <;>
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e7_apply, h0', h1']
    rw [hv]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
      (Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))

private theorem dl_mem_screenTransv_iff (x : dlDomain) (w : V12) :
    v12ToTangentV12 (dlMap x) w ∈ dlScreenTransv x ↔
      ∃ w1 w2 w3 : ℝ, w = w1 • dlW1 x.1 + w2 • dlW2 + w3 • dlW3 x.1 := by
  constructor
  · intro hw
    rcases Submodule.mem_sup.mp hw with ⟨u2, hu2, u13, hu13, hu⟩
    rw [Submodule.mem_span_singleton] at hu2; rcases hu2 with ⟨w2, rfl⟩
    rcases Submodule.mem_sup.mp hu13 with ⟨u1, hu1, u3, hu3, rfl⟩
    rw [Submodule.mem_span_singleton] at hu1 hu3
    rcases hu1 with ⟨w1, rfl⟩; rcases hu3 with ⟨w3, rfl⟩
    have hu' : w2 • dlW2 + (w1 • dlW1 x.1 + w3 • dlW3 x.1) = w := hu
    exact ⟨w1, w2, w3, by rw [← hu']; abel⟩
  · rintro ⟨w1, w2, w3, rfl⟩
    have heq : v12ToTangentV12 (dlMap x) (w1 • dlW1 x.1 + w2 • dlW2 + w3 • dlW3 x.1) =
        w2 • v12ToTangentV12 (dlMap x) dlW2 +
          (w1 • v12ToTangentV12 (dlMap x) (dlW1 x.1) +
            w3 • v12ToTangentV12 (dlMap x) (dlW3 x.1)) := by
      change w1 • dlW1 x.1 + w2 • dlW2 + w3 • dlW3 x.1 =
        w2 • dlW2 + (w1 • dlW1 x.1 + w3 • dlW3 x.1)
      abel
    rw [heq]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))

private theorem dl_rad_eq (x : dlDomain) :
    PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric dlMap x = dlRad x := by
  ext v; rw [PseudoRiemannian.mem_radicalDistribution_iff]; constructor
  · intro hortho
    let c8 : Fin 8 → ℝ := ![ofT7 v 2, ofT7 v 3, ofT7 v 4, ofT7 v 5, ofT7 v 6, 0, 0, 0]
    have hsplit : ofT7 v 0 • dlF1 x.1 + ofT7 v 1 • dlF2 x.1 +
        ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
        ∑ i : Fin 8, c8 i • dlFrame8 x.1 i = dlPush x v := by
      rw [Fin.sum_univ_eight]
      simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, add_zero]
      exact (dlPush_eq x v).symm
    have hev := dl_bilin_eval x (ofT7 v 0) (ofT7 v 1) 0 0 c8
    rw [hsplit] at hev
    have hkill : ∀ (k : Fin 5) (ek : Fin 7), dlFrame8 x.1 (Fin.castAdd 3 k) =
        dlPush x (toT7 x (e7 ek)) → c8 (Fin.castAdd 3 k) = 0 := fun k ek hek ↦ by
      have hk := hortho (toT7 x (e7 ek))
      rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply] at hk
      change indefR12Bilin (dlPush x v) (dlPush x (toT7 x (e7 ek))) = 0 at hk
      rw [← hek, hev.2.2.2.2 (Fin.castAdd 3 k)] at hk
      exact (mul_eq_zero.mp hk).resolve_right (ne_of_gt (dl_frame8_pos x (Fin.castAdd 3 k)))
    have h2 : ofT7 v 2 = 0 := hkill 0 2 (by rw [dlPush_e7]; rfl)
    have h3 : ofT7 v 3 = 0 := hkill 1 3 (by rw [dlPush_e7]; rfl)
    have h4 : ofT7 v 4 = 0 := hkill 2 4 (by rw [dlPush_e7]; rfl)
    have h5 : ofT7 v 5 = 0 := hkill 3 5 (by rw [dlPush_e7]; rfl)
    have h6 : ofT7 v 6 = 0 := hkill 4 6 (by rw [dlPush_e7]; rfl)
    have hv_eq : v = ofT7 v 0 • toT7 x (e7 0) + ofT7 v 1 • toT7 x (e7 1) := by
      change ofT7 v = ofT7 v 0 • e7 0 + ofT7 v 1 • e7 1
      ext i; fin_cases i <;> simp [h2, h3, h4, h5, h6, e7_apply]
    exact (dl_mem_rad_iff x v).mpr ⟨ofT7 v 0, ofT7 v 1, hv_eq.symm⟩
  · intro hv w
    rw [dl_mem_rad_iff] at hv; rcases hv with ⟨a, b, rfl⟩
    rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
    change indefR12Bilin (dlPush x (a • toT7 x (e7 0) + b • toT7 x (e7 1))) (dlPush x w) = 0
    have hpush : dlPush x (a • toT7 x (e7 0) + b • toT7 x (e7 1)) =
        a • dlF1 x.1 + b • dlF2 x.1 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    let c8 : Fin 8 → ℝ := ![ofT7 w 2, ofT7 w 3, ofT7 w 4, ofT7 w 5, ofT7 w 6, 0, 0, 0]
    have hsplit : ofT7 w 0 • dlF1 x.1 + ofT7 w 1 • dlF2 x.1 +
        ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
        ∑ i : Fin 8, c8 i • dlFrame8 x.1 i = dlPush x w := by
      rw [Fin.sum_univ_eight]
      simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, add_zero]
      exact (dlPush_eq x w).symm
    have hev := dl_bilin_eval x (ofT7 w 0) (ofT7 w 1) 0 0 c8
    rw [hsplit] at hev
    rw [hpush, indefR12Bilin_symm, map_add, map_smul, map_smul, hev.1, hev.2.1]
    simp

theorem dl_isImmersion :
    Manifold.IsImmersion 𝓘(ℝ, V7) 𝓘(ℝ, V12) ∞ dlMap :=
  ContMDiff.isImmersion_of_injective_mfderiv dlMap_contMDiff (by simp) dlPush_inj

/-- `LightlikeSubmanifold` structure on `dlMap : dlDomain → ℝ¹²₂`. -/
@[expose] noncomputable def dlLightlike :
    PseudoRiemannian.LightlikeSubmanifold (I' := 𝓘(ℝ, V7)) indefR12Metric dlMap where
  isImmersion := dl_isImmersion
  screen := dlScreen
  screenTransversal := dlScreenTransv
  lightlikeTransversal := dlLtr
  nontrivial_rad x := by
    have hm : toT7 x (e7 0) ∈
        PseudoRiemannian.radicalDistribution (I' := 𝓘(ℝ, V7)) indefR12Metric dlMap x := by
      rw [dl_rad_eq x]; exact (dl_mem_rad_iff x _).mpr ⟨1, 0, by simp⟩
    refine ⟨⟨⟨toT7 x (e7 0), hm⟩, 0, fun h ↦ ?_⟩⟩
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg (fun u ↦ ofT7 u.1) h)) 0
    simp [ofT7_zero, ofT7_toT7, e7_apply] at h0
  isCompl_rad_screen x := by
    rw [dl_rad_eq x, isCompl_iff]
    refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr fun v hv ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
    · rcases Submodule.mem_inf.mp hv with ⟨hr, hs⟩
      rw [dl_mem_rad_iff] at hr; rcases hr with ⟨a, b, rfl⟩
      rcases (dl_mem_screen_iff x _).mp hs with ⟨h0, h1⟩
      change (a • e7 0 + b • e7 1) 0 = 0 at h0
      change (a • e7 0 + b • e7 1) 1 = 0 at h1
      simp [e7_apply] at h0 h1; simp [h0, h1]
    · have hv : v = (ofT7 v 0 • toT7 x (e7 0) + ofT7 v 1 • toT7 x (e7 1)) +
          toT7 x (ofT7 v - (ofT7 v 0 • e7 0 + ofT7 v 1 • e7 1)) := by
        change ofT7 v = (ofT7 v 0 • e7 0 + ofT7 v 1 • e7 1) +
          (ofT7 v - (ofT7 v 0 • e7 0 + ofT7 v 1 • e7 1))
        abel
      have h0 : ofT7 (toT7 x (ofT7 v - (ofT7 v 0 • e7 0 + ofT7 v 1 • e7 1))) 0 = 0 := by
        rw [ofT7_toT7]; simp [e7_apply]
      have h1 : ofT7 (toT7 x (ofT7 v - (ofT7 v 0 • e7 0 + ofT7 v 1 • e7 1))) 1 = 0 := by
        rw [ofT7_toT7]; simp [e7_apply]
      rw [hv]
      exact Submodule.add_mem_sup
        ((dl_mem_rad_iff x _).mpr ⟨ofT7 v 0, ofT7 v 1, rfl⟩)
        ((dl_mem_screen_iff x _).mpr ⟨h0, h1⟩)
  nondegenerate_screen x := by
    have hleft : ∀ u ∈ dlScreen x,
        (∀ w ∈ dlScreen x,
          PseudoRiemannian.inducedMetric (I' := 𝓘(ℝ, V7)) indefR12Metric dlMap x u w = 0) →
        u = 0 := by
      intro u hu hortho; rcases (dl_mem_screen_iff x u).mp hu with ⟨h0, h1⟩
      let c8 : Fin 8 → ℝ := ![ofT7 u 2, ofT7 u 3, ofT7 u 4, ofT7 u 5, ofT7 u 6, 0, 0, 0]
      have hsplit : (0 : ℝ) • dlF1 x.1 + (0 : ℝ) • dlF2 x.1 +
          ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
          ∑ i : Fin 8, c8 i • dlFrame8 x.1 i = dlPush x u := by
        rw [Fin.sum_univ_eight]
        simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
          add_zero, zero_add]
        rw [dlPush_eq, h0, h1, zero_smul, zero_smul, add_zero, zero_add]
      have hev := dl_bilin_eval x 0 0 0 0 c8
      rw [hsplit] at hev
      have hkill : ∀ (k : Fin 5) (ek : Fin 7), ek.1 ≥ 2 →
          dlFrame8 x.1 (Fin.castAdd 3 k) = dlPush x (toT7 x (e7 ek)) →
          c8 (Fin.castAdd 3 k) = 0 := fun k ek hek_ge hek ↦ by
        have hk := hortho (toT7 x (e7 ek)) ((dl_mem_screen_iff x _).mpr (by
          fin_cases ek <;> (try exact absurd hek_ge (by decide)) <;>
            simp [ofT7_toT7, e7_apply]))
        rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply] at hk
        change indefR12Bilin (dlPush x u) (dlPush x (toT7 x (e7 ek))) = 0 at hk
        rw [← hek, hev.2.2.2.2 (Fin.castAdd 3 k)] at hk
        exact (mul_eq_zero.mp hk).resolve_right (ne_of_gt (dl_frame8_pos x (Fin.castAdd 3 k)))
      have h2 := hkill 0 2 (by decide) (by rw [dlPush_e7]; rfl)
      have h3 := hkill 1 3 (by decide) (by rw [dlPush_e7]; rfl)
      have h4 := hkill 2 4 (by decide) (by rw [dlPush_e7]; rfl)
      have h5 := hkill 3 5 (by decide) (by rw [dlPush_e7]; rfl)
      have h6 := hkill 4 6 (by decide) (by rw [dlPush_e7]; rfl)
      change ofT7 u = 0; ext i; fin_cases i <;> first
        | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
    exact ⟨fun ⟨u, hu⟩ hortho ↦ Subtype.ext (hleft u hu fun w hw ↦ hortho ⟨w, hw⟩),
      fun ⟨u, hu⟩ hortho ↦ Subtype.ext (hleft u hu fun w hw ↦ by
        have h := hortho ⟨w, hw⟩
        change PseudoRiemannian.inducedMetric
          (I' := 𝓘(ℝ, V7)) indefR12Metric dlMap x w u = 0 at h
        rwa [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply, indefR12Bilin_symm] at h)⟩
  screenTransversal_le_normal x w hw v := by
    rw [indefR12Metric_apply]
    rcases (dl_mem_screenTransv_iff x (tangentV12ToV12 w)).mp hw with ⟨w1, w2, w3, hweq⟩
    let c8 : Fin 8 → ℝ := ![ofT7 v 2, ofT7 v 3, ofT7 v 4, ofT7 v 5, ofT7 v 6, 0, 0, 0]
    have hsplit : ofT7 v 0 • dlF1 x.1 + ofT7 v 1 • dlF2 x.1 +
        ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
        ∑ i : Fin 8, c8 i • dlFrame8 x.1 i = dlPush x v := by
      rw [Fin.sum_univ_eight]
      simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, add_zero]
      exact (dlPush_eq x v).symm
    have hev := dl_bilin_eval x (ofT7 v 0) (ofT7 v 1) 0 0 c8
    rw [hsplit] at hev
    rw [indefR12Bilin_symm]
    change indefR12Bilin (dlPush x v) (tangentV12ToV12 w) = 0
    rw [hweq]; change indefR12Bilin (dlPush x v)
      (w1 • dlFrame8 x.1 5 + w2 • dlFrame8 x.1 6 + w3 • dlFrame8 x.1 7) = 0
    rw [map_add, map_add, map_smul, map_smul, map_smul, hev.2.2.2.2 5, hev.2.2.2.2 6,
      hev.2.2.2.2 7]
    simp [c8]
  disjoint_rad_screenTransversal x := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨⟨ξ, hξ, rfl⟩, hst⟩
    rw [SetLike.mem_coe, dl_rad_eq x, dl_mem_rad_iff] at hξ
    rcases hξ with ⟨a, b, rfl⟩
    rcases (dl_mem_screenTransv_iff x (tangentV12ToV12 _)).mp hst with ⟨w1, w2, w3, hw⟩
    let c : Fin 8 → ℝ := ![0, 0, 0, 0, 0, -w1, -w2, -w3]
    have h0 : a • dlF1 x.1 + b • dlF2 x.1 + ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
        ∑ i : Fin 8, c i • dlFrame8 x.1 i = 0 := by
      rw [Fin.sum_univ_eight]
      simp only [c, dlFrame8, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_smul, add_zero]
      have hp : dlPush x (a • toT7 x (e7 0) + b • toT7 x (e7 1)) =
          a • dlF1 x.1 + b • dlF2 x.1 := by
        rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
      have hw' : dlPush x (a • toT7 x (e7 0) + b • toT7 x (e7 1)) =
          w1 • dlW1 x.1 + w2 • dlW2 + w3 • dlW3 x.1 := hw
      rw [← hp, hw']; module
    obtain ⟨ha, hb, _⟩ := dl_decomp_unique x a b 0 0 c h0
    simp [ha, hb]
  sup_rad_screenTransversal_eq_normal x := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨ξ, hξ, rfl⟩ v
      exact (PseudoRiemannian.mem_radicalDistribution_iff indefR12Metric dlMap x ξ).mp hξ v
    · intro w hw v; rw [indefR12Metric_apply]
      rcases (dl_mem_screenTransv_iff x (tangentV12ToV12 w)).mp hw with ⟨w1, w2, w3, hweq⟩
      let c8 : Fin 8 → ℝ := ![ofT7 v 2, ofT7 v 3, ofT7 v 4, ofT7 v 5, ofT7 v 6, 0, 0, 0]
      have hsplit : ofT7 v 0 • dlF1 x.1 + ofT7 v 1 • dlF2 x.1 +
          ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
          ∑ i : Fin 8, c8 i • dlFrame8 x.1 i = dlPush x v := by
        rw [Fin.sum_univ_eight]
        simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_smul, add_zero]
        exact (dlPush_eq x v).symm
      have hev := dl_bilin_eval x (ofT7 v 0) (ofT7 v 1) 0 0 c8
      rw [hsplit] at hev; rw [indefR12Bilin_symm]
      change indefR12Bilin (dlPush x v) (tangentV12ToV12 w) = 0; rw [hweq]
      change indefR12Bilin (dlPush x v)
        (w1 • dlFrame8 x.1 5 + w2 • dlFrame8 x.1 6 + w3 • dlFrame8 x.1 7) = 0
      rw [map_add, map_add, map_smul, map_smul, map_smul, hev.2.2.2.2 5, hev.2.2.2.2 6,
        hev.2.2.2.2 7]; simp [c8]
    · intro z hz
      rcases dl_decomp x (tangentV12ToV12 z) with ⟨a0, a1, b0, b1, c, hzeq⟩
      have hev := dl_bilin_eval x a0 a1 b0 b1 c; rw [← hzeq] at hev
      have hb0 : b0 = 0 := by
        have h0 := hz (toT7 x (e7 0)); rw [indefR12Metric_apply] at h0
        change indefR12Bilin (tangentV12ToV12 z) (dlPush x (toT7 x (e7 0))) = 0 at h0
        have hp : dlPush x (toT7 x (e7 0)) = dlF1 x.1 := by rw [dlPush_e7]; rfl
        rw [hp, hev.1] at h0; exact h0
      have hb1 : b1 = 0 := by
        have h1 := hz (toT7 x (e7 1)); rw [indefR12Metric_apply] at h1
        change indefR12Bilin (tangentV12ToV12 z) (dlPush x (toT7 x (e7 1))) = 0 at h1
        have hp : dlPush x (toT7 x (e7 1)) = dlF2 x.1 := by rw [dlPush_e7]; rfl
        rw [hp, hev.2.1] at h1; exact h1
      have hkill : ∀ (k : Fin 5) (ek : Fin 7),
          dlFrame8 x.1 (Fin.castAdd 3 k) = dlPush x (toT7 x (e7 ek)) →
          c (Fin.castAdd 3 k) = 0 := fun k ek hek ↦ by
        have hj := hz (toT7 x (e7 ek)); rw [indefR12Metric_apply] at hj
        change indefR12Bilin (tangentV12ToV12 z) (dlPush x (toT7 x (e7 ek))) = 0 at hj
        rw [← hek, hev.2.2.2.2 (Fin.castAdd 3 k)] at hj
        exact (mul_eq_zero.mp hj).resolve_right (ne_of_gt (dl_frame8_pos x (Fin.castAdd 3 k)))
      have hc0 : c 0 = 0 := hkill 0 2 (by rw [dlPush_e7]; rfl)
      have hc1 : c 1 = 0 := hkill 1 3 (by rw [dlPush_e7]; rfl)
      have hc2 : c 2 = 0 := hkill 2 4 (by rw [dlPush_e7]; rfl)
      have hc3 : c 3 = 0 := hkill 3 5 (by rw [dlPush_e7]; rfl)
      have hc4 : c 4 = 0 := hkill 4 6 (by rw [dlPush_e7]; rfl)
      have hz_eq : z = mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (toT7 x (a0 • e7 0 + a1 • e7 1)) +
          v12ToTangentV12 (dlMap x) (c 5 • dlW1 x.1 + c 6 • dlW2 + c 7 • dlW3 x.1) := by
        change tangentV12ToV12 z = dlPush x (toT7 x (a0 • e7 0 + a1 • e7 1)) +
          (c 5 • dlW1 x.1 + c 6 • dlW2 + c 7 • dlW3 x.1)
        have hp : dlPush x (toT7 x (a0 • e7 0 + a1 • e7 1)) = a0 • dlF1 x.1 + a1 • dlF2 x.1 := by
          change dlPush x (a0 • toT7 x (e7 0) + a1 • toT7 x (e7 1)) = _
          rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
        rw [hp, hzeq, hb0, hb1, zero_smul, zero_smul, add_zero, Fin.sum_univ_eight]
        change _ = _ + (c 5 • dlFrame8 x.1 5 + c 6 • dlFrame8 x.1 6 + c 7 • dlFrame8 x.1 7)
        rw [hc0, hc1, hc2, hc3, hc4]; simp only [zero_smul, zero_add, add_zero]
      rw [hz_eq]
      exact Submodule.add_mem_sup ⟨toT7 x (a0 • e7 0 + a1 • e7 1), by
        rw [dl_rad_eq x]; exact (dl_mem_rad_iff x _).mpr ⟨a0, a1, rfl⟩, rfl⟩
        ((dl_mem_screenTransv_iff x _).mpr ⟨c 5, c 6, c 7, rfl⟩)
  nondegenerate_screenTransversal x := by
    have hleft : ∀ w ∈ dlScreenTransv x,
        (∀ u ∈ dlScreenTransv x, indefR12Metric (dlMap x) w u = 0) → w = 0 := by
      intro w hw hortho
      rcases (dl_mem_screenTransv_iff x (tangentV12ToV12 w)).mp hw with ⟨w1, w2, w3, hweq⟩
      let c8 : Fin 8 → ℝ := ![0, 0, 0, 0, 0, w1, w2, w3]
      have hsplit : (0 : ℝ) • dlF1 x.1 + (0 : ℝ) • dlF2 x.1 +
          ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
          ∑ i : Fin 8, c8 i • dlFrame8 x.1 i = tangentV12ToV12 w := by
        rw [Fin.sum_univ_eight, hweq]
        simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
          add_zero, zero_add]; rfl
      have hev := dl_bilin_eval x 0 0 0 0 c8; rw [hsplit] at hev
      have hkill : ∀ (k : Fin 8) (v : V12), v = dlFrame8 x.1 k →
          v12ToTangentV12 (dlMap x) v ∈ dlScreenTransv x → c8 k = 0 := fun k v hv hvm ↦ by
        have h := hortho (v12ToTangentV12 (dlMap x) v) hvm; rw [indefR12Metric_apply] at h
        change indefR12Bilin (tangentV12ToV12 w) v = 0 at h
        rw [hv, hev.2.2.2.2 k] at h
        exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (dl_frame8_pos x k))
      have hw1 := hkill 5 (dlW1 x.1) rfl
        ((dl_mem_screenTransv_iff x _).mpr ⟨1, 0, 0, by simp⟩)
      have hw2 := hkill 6 dlW2 rfl
        ((dl_mem_screenTransv_iff x _).mpr ⟨0, 1, 0, by simp⟩)
      have hw3 := hkill 7 (dlW3 x.1) rfl
        ((dl_mem_screenTransv_iff x _).mpr ⟨0, 0, 1, by simp⟩)
      change tangentV12ToV12 w = 0; rw [hweq]
      simp only [c8, Matrix.cons_val] at hw1 hw2 hw3
      rw [hw1, hw2, hw3]; simp
    exact ⟨fun ⟨w, hw⟩ hortho ↦ Subtype.ext (hleft w hw fun u hu ↦ hortho ⟨u, hu⟩),
      fun ⟨w, hw⟩ hortho ↦ Subtype.ext (hleft w hw fun u hu ↦ by
        have h := hortho ⟨u, hu⟩
        change indefR12Metric (dlMap x) u w = 0 at h
        rwa [indefR12Metric_apply, indefR12Bilin_symm] at h)⟩
  isotropic_ltr x {N₁ N₂} h1 h2 := by
    rw [dl_mem_ltr_iff] at h1 h2
    rcases h1 with ⟨a, b, rfl⟩; rcases h2 with ⟨c, d, rfl⟩
    rw [indefR12Metric_apply]
    change indefR12Bilin (a • dlN1 x.1 + b • dlN2 x.1) (c • dlN1 x.1 + d • dlN2 x.1) = 0
    have hr := dl_bilin_rad_ltr x.1
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2, mul_zero, add_zero]
  ortho_ltr_screen x {N₁} h1 {v} hv := by
    rw [dl_mem_ltr_iff] at h1; rcases h1 with ⟨a, b, rfl⟩
    rcases (dl_mem_screen_iff x v).mp hv with ⟨h0, h1v⟩
    let c8 : Fin 8 → ℝ := ![ofT7 v 2, ofT7 v 3, ofT7 v 4, ofT7 v 5, ofT7 v 6, 0, 0, 0]
    have hsplit : (0 : ℝ) • dlF1 x.1 + (0 : ℝ) • dlF2 x.1 +
        ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
        ∑ i : Fin 8, c8 i • dlFrame8 x.1 i = dlPush x v := by
      rw [Fin.sum_univ_eight]
      simp only [c8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
        add_zero, zero_add]
      rw [dlPush_eq, h0, h1v, zero_smul, zero_smul, add_zero, zero_add]
    have hev := dl_bilin_eval x 0 0 0 0 c8; rw [hsplit] at hev
    rw [indefR12Metric_apply]
    change indefR12Bilin (a • dlN1 x.1 + b • dlN2 x.1) (dlPush x v) = 0
    rw [indefR12Bilin_symm, map_add, map_smul, map_smul, hev.2.2.1, hev.2.2.2.1]; simp
  ortho_ltr_screenTransversal x {N₁ Z} h1 h2 := by
    rw [dl_mem_ltr_iff] at h1; rcases h1 with ⟨a, b, rfl⟩
    rcases (dl_mem_screenTransv_iff x (tangentV12ToV12 Z)).mp h2 with ⟨w1, w2, w3, hZ⟩
    rw [indefR12Metric_apply, indefR12Bilin_symm]
    change indefR12Bilin (tangentV12ToV12 Z) (a • dlN1 x.1 + b • dlN2 x.1) = 0; rw [hZ]
    change indefR12Bilin (w1 • dlFrame8 x.1 5 + w2 • dlFrame8 x.1 6 + w3 • dlFrame8 x.1 7)
      (a • dlN1 x.1 + b • dlN2 x.1) = 0
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      (dl_bilin_frame8_rad_ltr x.1 _).2.2.1, (dl_bilin_frame8_rad_ltr x.1 _).2.2.2,
      mul_zero, add_zero]
  nondegenerate_rad_ltr_left x {ξ} hξ hortho := by
    rw [dl_rad_eq x, dl_mem_rad_iff] at hξ; rcases hξ with ⟨a, b, rfl⟩
    have h0 := hortho (v12ToTangentV12 (dlMap x) (dlN1 x.1))
      ((dl_mem_ltr_iff x _).mpr ⟨1, 0, by simp⟩)
    have h1 := hortho (v12ToTangentV12 (dlMap x) (dlN2 x.1))
      ((dl_mem_ltr_iff x _).mpr ⟨0, 1, by simp⟩)
    simp only [indefR12Metric_apply] at h0 h1
    change indefR12Bilin (dlPush x (a • toT7 x (e7 0) + b • toT7 x (e7 1))) (dlN1 x.1) = 0 at h0
    change indefR12Bilin (dlPush x (a • toT7 x (e7 0) + b • toT7 x (e7 1))) (dlN2 x.1) = 0 at h1
    have hp : dlPush x (a • toT7 x (e7 0) + b • toT7 x (e7 1)) =
        a • dlF1 x.1 + b • dlF2 x.1 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have hr := dl_bilin_rad_ltr x.1
    rw [hp, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      indefR12Bilin_symm (dlF1 _), indefR12Bilin_symm (dlF2 _),
      hr.2.2.2.2.1, hr.2.2.2.2.2.1] at h0
    rw [hp, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      indefR12Bilin_symm (dlF1 _), indefR12Bilin_symm (dlF2 _),
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1] at h1
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 h1; simp [h0, h1]
  nondegenerate_rad_ltr_right x {N₁} hN hortho := by
    rw [dl_mem_ltr_iff] at hN; rcases hN with ⟨a, b, rfl⟩
    have h0 := hortho (toT7 x (e7 0))
      (by rw [dl_rad_eq x]; exact (dl_mem_rad_iff x _).mpr ⟨1, 0, by simp⟩)
    have h1 := hortho (toT7 x (e7 1))
      (by rw [dl_rad_eq x]; exact (dl_mem_rad_iff x _).mpr ⟨0, 1, by simp⟩)
    simp only [indefR12Metric_apply] at h0 h1
    change indefR12Bilin (dlPush x (toT7 x (e7 0))) (a • dlN1 x.1 + b • dlN2 x.1) = 0 at h0
    change indefR12Bilin (dlPush x (toT7 x (e7 1))) (a • dlN1 x.1 + b • dlN2 x.1) = 0 at h1
    have hp0 : dlPush x (toT7 x (e7 0)) = dlF1 x.1 := by rw [dlPush_e7]; rfl
    have hp1 : dlPush x (toT7 x (e7 1)) = dlF2 x.1 := by rw [dlPush_e7]; rfl
    have hr := dl_bilin_rad_ltr x.1
    rw [hp0, map_add, map_smul, map_smul,
      indefR12Bilin_symm (dlF1 _), indefR12Bilin_symm (dlF1 _),
      hr.2.2.2.2.1, hr.2.2.2.2.2.2.1] at h0
    rw [hp1, map_add, map_smul, map_smul,
      indefR12Bilin_symm (dlF2 _), indefR12Bilin_symm (dlF2 _),
      hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1] at h1
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 h1; simp [h0, h1]
  disjoint_ltr_screenTransversal x := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; intro z hz
    rcases Submodule.mem_inf.mp hz with ⟨hl, hs⟩
    rw [dl_mem_ltr_iff] at hl; rcases hl with ⟨a, b, rfl⟩
    rcases (dl_mem_screenTransv_iff x (tangentV12ToV12 _)).mp hs with ⟨w1, w2, w3, hw⟩
    let c : Fin 8 → ℝ := ![0, 0, 0, 0, 0, -w1, -w2, -w3]
    have h0 : (0 : ℝ) • dlF1 x.1 + (0 : ℝ) • dlF2 x.1 + (a • dlN1 x.1 + b • dlN2 x.1) +
        ∑ i : Fin 8, c i • dlFrame8 x.1 i = 0 := by
      rw [Fin.sum_univ_eight]
      simp only [c, dlFrame8, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_smul, add_zero, zero_add]
      have hw' : a • dlN1 x.1 + b • dlN2 x.1 =
          w1 • dlW1 x.1 + w2 • dlW2 + w3 • dlW3 x.1 := hw
      rw [hw']; module
    obtain ⟨_, _, ha, hb, _⟩ := dl_decomp_unique x 0 0 a b c h0
    simp [ha, hb]
  isCompl_tangent_transversal x := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr fun z hz ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
    · rcases Submodule.mem_inf.mp hz with ⟨⟨y, hyz⟩, htr⟩
      rcases Submodule.mem_sup.mp htr with ⟨nl, hnl, ns, hns, heq⟩
      rw [dl_mem_ltr_iff] at hnl; rcases hnl with ⟨a, b, rfl⟩
      rcases (dl_mem_screenTransv_iff x (tangentV12ToV12 ns)).mp hns with ⟨w1, w2, w3, hns_eq⟩
      have hyz' : dlPush x y = tangentV12ToV12 z := congrArg tangentV12ToV12 hyz
      let c : Fin 8 → ℝ := ![ofT7 y 2, ofT7 y 3, ofT7 y 4, ofT7 y 5, ofT7 y 6, -w1, -w2, -w3]
      have h0 : ofT7 y 0 • dlF1 x.1 + ofT7 y 1 • dlF2 x.1 +
          ((-a) • dlN1 x.1 + (-b) • dlN2 x.1) + ∑ i : Fin 8, c i • dlFrame8 x.1 i = 0 := by
        have hzeq : dlPush x y = (a • dlN1 x.1 + b • dlN2 x.1) +
            (w1 • dlW1 x.1 + w2 • dlW2 + w3 • dlW3 x.1) := by
          calc dlPush x y = tangentV12ToV12 z := hyz'
            _ = tangentV12ToV12 (a • v12ToTangentV12 (dlMap x) (dlN1 x.1) +
                b • v12ToTangentV12 (dlMap x) (dlN2 x.1) + ns) := by rw [← heq]
            _ = (a • dlN1 x.1 + b • dlN2 x.1) + tangentV12ToV12 ns := rfl
            _ = (a • dlN1 x.1 + b • dlN2 x.1) + (w1 • dlW1 x.1 + w2 • dlW2 + w3 • dlW3 x.1) := by
              rw [hns_eq]
        rw [Fin.sum_univ_eight]
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsplit : ofT7 y 0 • dlF1 x.1 + ofT7 y 1 • dlF2 x.1 +
            (ofT7 y 2 • dlFrame8 x.1 0 + ofT7 y 3 • dlFrame8 x.1 1 +
              ofT7 y 4 • dlFrame8 x.1 2 + ofT7 y 5 • dlFrame8 x.1 3 +
              ofT7 y 6 • dlFrame8 x.1 4) = dlPush x y := (dlPush_eq x y).symm
        calc _ = dlPush x y + ((-a) • dlN1 x.1 + (-b) • dlN2 x.1) +
              -(w1 • dlW1 x.1 + w2 • dlW2 + w3 • dlW3 x.1) := by
              rw [← hsplit]; simp only [dlFrame8, Fin.isValue, Matrix.cons_val]; module
          _ = 0 := by rw [hzeq]; module
      obtain ⟨_, _, ha, hb, hw⟩ :=
        dl_decomp_unique x (ofT7 y 0) (ofT7 y 1) (-a) (-b) c h0
      have ha0 : a = 0 := neg_eq_zero.mp ha; have hb0 : b = 0 := neg_eq_zero.mp hb
      have hw1 : w1 = 0 := neg_eq_zero.mp (hw 5)
      have hw2 : w2 = 0 := neg_eq_zero.mp (hw 6)
      have hw3 : w3 = 0 := neg_eq_zero.mp (hw 7)
      change tangentV12ToV12 z = 0; rw [← heq]
      change (a • dlN1 x.1 + b • dlN2 x.1) + tangentV12ToV12 ns = 0
      rw [hns_eq, ha0, hb0, hw1, hw2, hw3]; simp
    · rcases dl_decomp x (tangentV12ToV12 z) with ⟨a0, a1, b0, b1, c, hzeq⟩
      let y : V7 := a0 • e7 0 + a1 • e7 1 +
        (c 0 • e7 2 + c 1 • e7 3 + c 2 • e7 4 + c 3 • e7 5 + c 4 • e7 6)
      have hsplit : z = mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (toT7 x y) +
          ((b0 • v12ToTangentV12 (dlMap x) (dlN1 x.1) +
              b1 • v12ToTangentV12 (dlMap x) (dlN2 x.1)) +
            v12ToTangentV12 (dlMap x)
              (c 5 • dlW1 x.1 + c 6 • dlW2 + c 7 • dlW3 x.1)) := by
        change tangentV12ToV12 z = dlPush x (toT7 x y) +
          ((b0 • dlN1 x.1 + b1 • dlN2 x.1) + (c 5 • dlW1 x.1 + c 6 • dlW2 + c 7 • dlW3 x.1))
        have hyp : dlPush x (toT7 x y) = a0 • dlF1 x.1 + a1 • dlF2 x.1 +
            (c 0 • dlFrame8 x.1 0 + c 1 • dlFrame8 x.1 1 + c 2 • dlFrame8 x.1 2 +
              c 3 • dlFrame8 x.1 3 + c 4 • dlFrame8 x.1 4) := by
          change dlPush x (a0 • toT7 x (e7 0) + a1 • toT7 x (e7 1) +
            (c 0 • toT7 x (e7 2) + c 1 • toT7 x (e7 3) + c 2 • toT7 x (e7 4) +
              c 3 • toT7 x (e7 5) + c 4 • toT7 x (e7 6))) = _
          simp only [dlPush_add, dlPush_smul, dlPush_e7]; dsimp only [dlFrame8]; rfl
        rw [hyp, hzeq, Fin.sum_univ_eight]
        change _ = _ + ((b0 • dlN1 x.1 + b1 • dlN2 x.1) +
          (c 5 • dlFrame8 x.1 5 + c 6 • dlFrame8 x.1 6 + c 7 • dlFrame8 x.1 7)); abel
      rw [hsplit]
      exact Submodule.add_mem_sup ⟨toT7 x y, rfl⟩
        (Submodule.add_mem_sup ((dl_mem_ltr_iff x _).mpr ⟨b0, b1, rfl⟩)
          ((dl_mem_screenTransv_iff x _).mpr ⟨c 5, c 6, c 7, rfl⟩))

private theorem dl_J_rel (x : dlDomain) :
    let r2 := (x.1 0 + 1) ^ 2 + x.1 1 ^ 2
    indefR12J₀ (dlF1 x.1) = dlF2 x.1 ∧
    indefR12J₀ (dlF2 x.1) = -dlF1 x.1 ∧
    indefR12J₀ (dlN1 x.1) = dlN2 x.1 ∧
    indefR12J₀ (dlN2 x.1) = -dlN1 x.1 ∧
    indefR12J₀ (dlF3 x.1) = dlF4 + dlW1 x.1 ∧
    indefR12J₀ dlF4 = -(r2 + 1)⁻¹ • dlF3 x.1 + (r2 + 1)⁻¹ • dlW3 x.1 ∧
    indefR12J₀ dlF5 = dlF6 ∧
    indefR12J₀ dlF6 = -dlF5 ∧
    indefR12J₀ dlF7 = dlW2 := by
  have hx : 0 < (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 := x.2
  have hr : (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1 ≠ 0 := by linarith
  have h4_mul : ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1) • indefR12J₀ dlF4 = -dlF3 x.1 + dlW3 x.1 := by
    ext i; fin_cases i <;> simp [indefR12J₀_apply, dlF4, dlF3, dlW3]
  have h4 : indefR12J₀ dlF4 = -(((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹) • dlF3 x.1 +
      ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹ • dlW3 x.1 := by
    have hinv := congrArg ((((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹) • ·) h4_mul
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul, smul_add, smul_neg, ← neg_smul] at hinv
  exact ⟨by ext i; fin_cases i <;> simp [indefR12J₀_apply, dlF1, dlF2],
    by ext i; fin_cases i <;> simp [indefR12J₀_apply, dlF1, dlF2],
    by ext i; fin_cases i <;> simp [indefR12J₀_apply, dlN1, dlN2],
    by ext i; fin_cases i <;> simp [indefR12J₀_apply, dlN1, dlN2],
    by ext i; fin_cases i <;> simp [indefR12J₀_apply, dlF3, dlF4, dlW1],
    h4, by ext i; fin_cases i <;> simp [indefR12J₀_apply, dlF5, dlF6],
    by ext i; fin_cases i <;> simp [indefR12J₀_apply, dlF5, dlF6],
    by ext i; fin_cases i <;> simp [indefR12J₀_apply, dlF7, dlW2]⟩

private theorem dl_J_W1_W3 (x : dlDomain) :
    let r2 := (x.1 0 + 1) ^ 2 + x.1 1 ^ 2
    indefR12J₀ (dlW1 x.1) = -(r2 / (r2 + 1)) • dlF3 x.1 - (r2 + 1)⁻¹ • dlW3 x.1 ∧
    indefR12J₀ (dlW3 x.1) = (-r2) • dlF4 + dlW1 x.1 := by
  have hx : 0 < (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 := x.2
  have hr : (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1 ≠ 0 := by linarith
  have h := dl_J_rel x
  constructor
  · have h1 := congrArg indefR12J₀ h.2.2.2.2.1
    rw [indefR12J₀_sq, map_add, h.2.2.2.2.2.1, neg_smul] at h1
    have h2 := eq_sub_of_add_eq' h1.symm
    let d : ℝ := (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1
    have h3 : d • indefR12J₀ (dlW1 x.1) =
        d • (-(((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) / d) • dlF3 x.1 - d⁻¹ • dlW3 x.1) := by
      rw [h2, smul_sub, smul_add, smul_neg, smul_neg, smul_smul, mul_inv_cancel₀ hr, one_smul,
        smul_smul, mul_inv_cancel₀ hr, one_smul, smul_sub, neg_smul, smul_neg, smul_smul,
        mul_div_cancel₀ _ hr, smul_smul, mul_inv_cancel₀ hr, one_smul]
      ext i; fin_cases i <;> simp [dlF3, dlW3, d] <;> ring
    have h4 := congrArg (d⁻¹ • ·) h3
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul, smul_smul, inv_mul_cancel₀ hr, one_smul] at h4
  · have h1 := congrArg indefR12J₀ h.2.2.2.2.2.1
    rw [indefR12J₀_sq, map_add, map_smul, map_smul, neg_smul, h.2.2.2.2.1] at h1
    rw [add_comm] at h1
    have h2 := eq_sub_of_add_eq h1.symm
    rw [sub_neg_eq_add] at h2
    have h3 := congrArg (((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1) • ·) h2
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, smul_add, smul_smul,
      mul_inv_cancel₀ hr, one_smul, smul_neg] at h3
    rw [h3]; module

private theorem dl_proj_decomp (x : dlDomain) (v : V7) (a b : ℝ) {w : V12}
    (hw : v12ToTangentV12 (dlMap x) w ∈ dlScreenTransv x) :
    dlLightlike.tanProj x (v12ToTangentV12 (dlMap x)
      (dlPush x (toT7 x v) + (a • dlN1 x.1 + b • dlN2 x.1) + w)) = toT7 x v ∧
    (dlLightlike.ltrProj x (v12ToTangentV12 (dlMap x)
      (dlPush x (toT7 x v) + (a • dlN1 x.1 + b • dlN2 x.1) + w)) :
      TangentSpace 𝓘(ℝ, V12) (dlMap x)) =
      a • v12ToTangentV12 (dlMap x) (dlN1 x.1) + b • v12ToTangentV12 (dlMap x) (dlN2 x.1) ∧
    (dlLightlike.screenTransvProj x (v12ToTangentV12 (dlMap x)
      (dlPush x (toT7 x v) + (a • dlN1 x.1 + b • dlN2 x.1) + w)) :
      TangentSpace 𝓘(ℝ, V12) (dlMap x)) = v12ToTangentV12 (dlMap x) w := by
  have hltr : a • v12ToTangentV12 (dlMap x) (dlN1 x.1) +
      b • v12ToTangentV12 (dlMap x) (dlN2 x.1) ∈ dlLightlike.lightlikeTransversal x :=
    (dl_mem_ltr_iff x _).mpr ⟨a, b, rfl⟩
  have hw' : v12ToTangentV12 (dlMap x) w ∈ dlLightlike.screenTransversal x := hw
  have heq : v12ToTangentV12 (dlMap x)
      (dlPush x (toT7 x v) + (a • dlN1 x.1 + b • dlN2 x.1) + w) =
      mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (toT7 x v) +
        (a • v12ToTangentV12 (dlMap x) (dlN1 x.1) +
          b • v12ToTangentV12 (dlMap x) (dlN2 x.1)) +
        v12ToTangentV12 (dlMap x) w := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, map_add, map_add, dlLightlike.tanProj_mfderiv,
      dlLightlike.tanProj_of_mem_ltr x hltr,
      dlLightlike.tanProj_of_mem_screenTransversal x hw', add_zero, add_zero]
  · rw [heq, map_add, map_add, Submodule.coe_add, Submodule.coe_add,
      dlLightlike.ltrProj_mfderiv, dlLightlike.ltrProj_of_mem_ltr x hltr,
      dlLightlike.ltrProj_of_mem_screenTransversal x hw', zero_add, add_zero]
  · rw [heq, map_add, map_add, Submodule.coe_add, Submodule.coe_add,
      dlLightlike.screenTransvProj_mfderiv, dlLightlike.screenTransvProj_of_mem_ltr x hltr,
      dlLightlike.screenTransvProj_of_mem_screenTransversal x hw', zero_add, zero_add]

/-- `SASISubmanifold` structure on `dlMap : dlDomain → ℝ¹²₂`. -/
@[expose] noncomputable def dlSASI : SASISubmanifold dlLightlike indefR12IsKaehler where
  D x := Submodule.span ℝ {toT7 x (e7 4), toT7 x (e7 5)}
  Dstar x := Submodule.span ℝ {toT7 x (e7 6)}
  D0 x := Submodule.span ℝ {toT7 x (e7 2)}
  D1 x := Submodule.span ℝ {toT7 x (e7 3)}
  D2 x := Submodule.span ℝ {v12ToTangentV12 (dlMap x) (dlW1 x.1)}
  D3 x := Submodule.span ℝ {v12ToTangentV12 (dlMap x) (dlW3 x.1)}
  D_le_screen _ := le_sup_of_le_left le_sup_left
  Dstar_le_screen _ := le_sup_of_le_left le_sup_right
  D0_le_screen _ := le_sup_of_le_right le_sup_left
  D1_le_screen _ := le_sup_of_le_right le_sup_right
  D2_le_screenTransversal _ := le_sup_of_le_right le_sup_left
  D3_le_screenTransversal _ := le_sup_of_le_right le_sup_right
  sup_screen_eq _ := rfl
  ortho_D_Dstar x {u v} hu hv := by
    rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
    rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
    change indefR12Bilin (dlPush x (a • toT7 x (e7 4) + b • toT7 x (e7 5)))
      (dlPush x (c • toT7 x (e7 6))) = 0
    have h1 : dlPush x (a • toT7 x (e7 4) + b • toT7 x (e7 5)) =
        a • dlFrame8 x.1 2 + b • dlFrame8 x.1 3 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have h2 : dlPush x (c • toT7 x (e7 6)) = c • dlFrame8 x.1 4 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    rw [h1, h2]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      dl_frame8_ortho x.1 2 4 (by decide), dl_frame8_ortho x.1 3 4 (by decide), mul_zero, add_zero]
  ortho_D_D0 x {u v} hu hv := by
    rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
    rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
    change indefR12Bilin (dlPush x (a • toT7 x (e7 4) + b • toT7 x (e7 5)))
      (dlPush x (c • toT7 x (e7 2))) = 0
    have h1 : dlPush x (a • toT7 x (e7 4) + b • toT7 x (e7 5)) =
        a • dlFrame8 x.1 2 + b • dlFrame8 x.1 3 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have h2 : dlPush x (c • toT7 x (e7 2)) = c • dlFrame8 x.1 0 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    rw [h1, h2]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      dl_frame8_ortho x.1 2 0 (by decide), dl_frame8_ortho x.1 3 0 (by decide), mul_zero, add_zero]
  ortho_D_D1 x {u v} hu hv := by
    rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
    rw [Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
    change indefR12Bilin (dlPush x (a • toT7 x (e7 4) + b • toT7 x (e7 5)))
      (dlPush x (c • toT7 x (e7 3))) = 0
    have h1 : dlPush x (a • toT7 x (e7 4) + b • toT7 x (e7 5)) =
        a • dlFrame8 x.1 2 + b • dlFrame8 x.1 3 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have h2 : dlPush x (c • toT7 x (e7 3)) = c • dlFrame8 x.1 1 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    rw [h1, h2]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      dl_frame8_ortho x.1 2 1 (by decide), dl_frame8_ortho x.1 3 1 (by decide), mul_zero, add_zero]
  ortho_Dstar_D0 x {u v} hu hv := by
    rw [Submodule.mem_span_singleton] at hu hv; rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
    change indefR12Bilin (dlPush x (a • toT7 x (e7 6))) (dlPush x (b • toT7 x (e7 2))) = 0
    have h1 : dlPush x (a • toT7 x (e7 6)) = a • dlFrame8 x.1 4 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    have h2 : dlPush x (b • toT7 x (e7 2)) = b • dlFrame8 x.1 0 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    rw [h1, h2]
    simp only [map_smul, smul_apply, smul_eq_mul, dl_frame8_ortho x.1 4 0 (by decide), mul_zero]
  ortho_Dstar_D1 x {u v} hu hv := by
    rw [Submodule.mem_span_singleton] at hu hv; rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
    change indefR12Bilin (dlPush x (a • toT7 x (e7 6))) (dlPush x (b • toT7 x (e7 3))) = 0
    have h1 : dlPush x (a • toT7 x (e7 6)) = a • dlFrame8 x.1 4 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    have h2 : dlPush x (b • toT7 x (e7 3)) = b • dlFrame8 x.1 1 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    rw [h1, h2]
    simp only [map_smul, smul_apply, smul_eq_mul, dl_frame8_ortho x.1 4 1 (by decide), mul_zero]
  ortho_D0_D1 x {u v} hu hv := by
    rw [Submodule.mem_span_singleton] at hu hv; rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    rw [PseudoRiemannian.inducedMetric_apply, indefR12Metric_apply]
    change indefR12Bilin (dlPush x (a • toT7 x (e7 2))) (dlPush x (b • toT7 x (e7 3))) = 0
    have h1 : dlPush x (a • toT7 x (e7 2)) = a • dlFrame8 x.1 0 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    have h2 : dlPush x (b • toT7 x (e7 3)) = b • dlFrame8 x.1 1 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    rw [h1, h2]
    simp only [map_smul, smul_apply, smul_eq_mul, dl_frame8_ortho x.1 0 1 (by decide), mul_zero]
  sup_screenTransversal_eq x := by
    simp only [indefR12J_toEndomorphism]
    rw [Submodule.map_span, Set.image_singleton, Submodule.map_span, Set.image_singleton]
    have hp : dlPush x (toT7 x (e7 6)) = dlF7 := by rw [dlPush_e7]; rfl
    change Submodule.span ℝ
        {v12ToTangentV12 (dlMap x) (indefR12J₀ (dlPush x (toT7 x (e7 6))))} ⊔ _ =
      dlScreenTransv x
    rw [hp, (dl_J_rel x).2.2.2.2.2.2.2.2]; rfl
  ortho_D2_D3 x {u v} hu hv := by
    rw [Submodule.mem_span_singleton] at hu hv; rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    rw [indefR12Metric_apply]
    change indefR12Bilin (a • dlFrame8 x.1 5) (b • dlFrame8 x.1 7) = 0
    simp only [map_smul, smul_apply, smul_eq_mul, dl_frame8_ortho x.1 5 7 (by decide), mul_zero]
  D_invariant x {u} hu := by
    rw [Submodule.mem_span_pair] at hu; rcases hu with ⟨a, b, rfl⟩
    refine ⟨(-b) • toT7 x (e7 4) + a • toT7 x (e7 5),
      Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, ?_⟩
    simp only [indefR12J_toEndomorphism]
    change v12ToTangentV12 (dlMap x) (indefR12J₀ (dlPush x _)) =
      v12ToTangentV12 (dlMap x) (dlPush x _)
    have hp1 : dlPush x (a • toT7 x (e7 4) + b • toT7 x (e7 5)) = a • dlF5 + b • dlF6 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have hp2 : dlPush x ((-b) • toT7 x (e7 4) + a • toT7 x (e7 5)) =
        (-b) • dlF5 + a • dlF6 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    rw [hp1, hp2, map_add, map_smul, map_smul, (dl_J_rel x).2.2.2.2.2.2.1,
      (dl_J_rel x).2.2.2.2.2.2.2.1]
    congr 1; module
  Dstar_antiInvariant x {u} hu := by
    rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    change v12ToTangentV12 (dlMap x) (indefR12J₀ (dlPush x _)) ∈ dlScreenTransv x
    have hp : dlPush x (a • toT7 x (e7 6)) = a • dlF7 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    rw [hp, map_smul, (dl_J_rel x).2.2.2.2.2.2.2.2]
    exact (dl_mem_screenTransv_iff x _).mpr ⟨0, a, 0, by simp⟩
  rad_invariant x {ξ} hξ := by
    rw [dl_rad_eq x, dl_mem_rad_iff] at hξ; rcases hξ with ⟨a, b, rfl⟩
    refine ⟨(-b) • toT7 x (e7 0) + a • toT7 x (e7 1),
      by rw [dl_rad_eq x]; exact (dl_mem_rad_iff x _).mpr ⟨_, _, rfl⟩, ?_⟩
    simp only [indefR12J_toEndomorphism]
    change v12ToTangentV12 (dlMap x) (indefR12J₀ (dlPush x _)) =
      v12ToTangentV12 (dlMap x) (dlPush x _)
    have hp1 : dlPush x (a • toT7 x (e7 0) + b • toT7 x (e7 1)) =
        a • dlF1 x.1 + b • dlF2 x.1 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have hp2 : dlPush x ((-b) • toT7 x (e7 0) + a • toT7 x (e7 1)) =
        (-b) • dlF1 x.1 + a • dlF2 x.1 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    rw [hp1, hp2, map_add, map_smul, map_smul, (dl_J_rel x).1, (dl_J_rel x).2.1]
    congr 1; module
  ltr_invariant x {N₁} hN := by
    change N₁ ∈ dlLtr x at hN
    rw [dl_mem_ltr_iff] at hN; rcases hN with ⟨a, b, rfl⟩
    simp only [indefR12J_toEndomorphism]
    change v12ToTangentV12 (dlMap x) (indefR12J₀ (a • dlN1 x.1 + b • dlN2 x.1)) ∈ dlLtr x
    rw [map_add, map_smul, map_smul, (dl_J_rel x).2.2.1, (dl_J_rel x).2.2.2.1]
    have heq : a • dlN2 x.1 + b • -dlN1 x.1 = (-b) • dlN1 x.1 + a • dlN2 x.1 := by module
    change v12ToTangentV12 (dlMap x) (a • dlN2 x.1 + b • -dlN1 x.1) ∈ dlLtr x
    rw [heq]; exact (dl_mem_ltr_iff x _).mpr ⟨-b, a, rfl⟩
  J_D0_subset x {u} hu := by
    rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    have hp : dlPush x (a • toT7 x (e7 2)) = a • dlF3 x.1 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    have h4 : dlPush x (toT7 x (e7 3)) = dlF4 := by rw [dlPush_e7]; rfl
    change v12ToTangentV12 (dlMap x) (indefR12J₀ (dlPush x _)) ∈ _
    rw [hp, map_smul, (dl_J_rel x).2.2.2.2.1, smul_add, ← h4]
    exact Submodule.add_mem_sup
      ⟨a • toT7 x (e7 3), Submodule.smul_mem _ _ (Submodule.subset_span rfl), by
        rw [map_smul]; rfl⟩
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  J_D1_subset x {u} hu := by
    rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    have hp : dlPush x (a • toT7 x (e7 3)) = a • dlF4 := by
      rw [dlPush_smul, dlPush_e7]; rfl
    have h3 : dlPush x (toT7 x (e7 2)) = dlF3 x.1 := by rw [dlPush_e7]; rfl
    change v12ToTangentV12 (dlMap x) (indefR12J₀ (dlPush x _)) ∈ _
    rw [hp, map_smul, (dl_J_rel x).2.2.2.2.2.1, smul_add, smul_smul, smul_smul, ← h3]
    exact Submodule.add_mem_sup
      ⟨(a * -(((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹)) • toT7 x (e7 2),
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), by rw [map_smul]; rfl⟩
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  J_D2_subset x {Z} hZ := by
    rw [Submodule.mem_span_singleton] at hZ; rcases hZ with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    have h3 : dlPush x (toT7 x (e7 2)) = dlF3 x.1 := by rw [dlPush_e7]; rfl
    change v12ToTangentV12 (dlMap x) (indefR12J₀ (a • dlW1 x.1)) ∈ _
    rw [map_smul, (dl_J_W1_W3 x).1]
    have heq : a • (-(((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) /
            ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)) • dlF3 x.1 -
          ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹ • dlW3 x.1) =
        (a * -(((x.1 0 + 1) ^ 2 + x.1 1 ^ 2) /
          ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1))) • dlF3 x.1 +
          (a * -(((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹)) • dlW3 x.1 := by module
    change v12ToTangentV12 (dlMap x) _ ∈ _; rw [heq, ← h3]
    exact Submodule.add_mem_sup
      ⟨_ • toT7 x (e7 2), Submodule.smul_mem _ _ (Submodule.subset_span rfl),
        by rw [map_smul]; rfl⟩
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  J_D3_subset x {Z} hZ := by
    rw [Submodule.mem_span_singleton] at hZ; rcases hZ with ⟨a, rfl⟩
    simp only [indefR12J_toEndomorphism]
    have h4 : dlPush x (toT7 x (e7 3)) = dlF4 := by rw [dlPush_e7]; rfl
    change v12ToTangentV12 (dlMap x) (indefR12J₀ (a • dlW3 x.1)) ∈ _
    rw [map_smul, (dl_J_W1_W3 x).2, smul_add, smul_smul, ← h4]
    exact Submodule.add_mem_sup
      ⟨(a * -((x.1 0 + 1) ^ 2 + x.1 1 ^ 2)) • toT7 x (e7 3),
        Submodule.smul_mem _ _ (Submodule.subset_span rfl), by rw [map_smul]; rfl⟩
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  mu_subset_transvJ_Dplus x {Z} hZ := by
    rcases Submodule.mem_sup.mp hZ with ⟨Z2, hZ2, Z3, hZ3, rfl⟩
    rw [Submodule.mem_span_singleton] at hZ2 hZ3
    rcases hZ2 with ⟨a, rfl⟩; rcases hZ3 with ⟨b, rfl⟩
    let r2 : ℝ := (x.1 0 + 1) ^ 2 + x.1 1 ^ 2
    have hx : 0 < (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 := x.2
    have hr : r2 + 1 ≠ 0 := by dsimp only [r2]; linarith
    refine ⟨a • toT7 x (e7 2) + (b * (r2 + 1)) • toT7 x (e7 3),
      Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)), ?_⟩
    simp only [indefR12J_toEndomorphism]
    have hp : dlPush x (a • toT7 x (e7 2) + (b * (r2 + 1)) • toT7 x (e7 3)) =
        a • dlF3 x.1 + (b * (r2 + 1)) • dlF4 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have hproj := (dl_proj_decomp x
      ((-(b * (r2 + 1) * (r2 + 1)⁻¹)) • e7 2 + a • e7 3) 0 0 (w := a • dlW1 x.1 + b • dlW3 x.1)
      ((dl_mem_screenTransv_iff x _).mpr ⟨a, 0, b, by module⟩)).2.2
    have heq : dlPush x (toT7 x ((-(b * (r2 + 1) * (r2 + 1)⁻¹)) • e7 2 + a • e7 3)) +
          ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) + (a • dlW1 x.1 + b • dlW3 x.1) =
        indefR12J₀ (dlPush x (a • toT7 x (e7 2) + (b * (r2 + 1)) • toT7 x (e7 3))) := by
      have hp2 : dlPush x (toT7 x ((-(b * (r2 + 1) * (r2 + 1)⁻¹)) • e7 2 + a • e7 3)) =
          (-(b * (r2 + 1) * (r2 + 1)⁻¹)) • dlF3 x.1 + a • dlF4 := by
        change dlPush x ((-(b * (r2 + 1) * (r2 + 1)⁻¹)) • toT7 x (e7 2) +
          a • toT7 x (e7 3)) = _
        rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
      have hcoef : (b * (r2 + 1)) * (-(r2 + 1)⁻¹) = -b := by
        rw [mul_neg, mul_assoc, mul_inv_cancel₀ hr, mul_one]
      have hcoef2 : (b * (r2 + 1)) * (r2 + 1)⁻¹ = b := by
        rw [mul_assoc, mul_inv_cancel₀ hr, mul_one]
      have hcoef' : -(b * (r2 + 1) * (r2 + 1)⁻¹) = -b := by
        rw [mul_assoc b, mul_inv_cancel₀ hr, mul_one]
      rw [hp, hp2, hcoef', map_add, map_smul, map_smul, (dl_J_rel x).2.2.2.2.1,
        (dl_J_rel x).2.2.2.2.2.1, smul_add, smul_add, smul_smul, smul_smul, hcoef, hcoef2]
      simp only [zero_smul, add_zero]; module
    change _ = v12ToTangentV12 (dlMap x) (a • dlW1 x.1 + b • dlW3 x.1)
    change (dlLightlike.screenTransvProj x (v12ToTangentV12 (dlMap x)
      (indefR12J₀ (dlPush x (a • toT7 x (e7 2) + (b * (r2 + 1)) • toT7 x (e7 3))))) :
      TangentSpace 𝓘(ℝ, V12) (dlMap x)) = _
    rw [← heq]; exact hproj
  tanJ_ne_zero_of_mem_Dplus x {v} hv hne := by
    rcases Submodule.mem_sup.mp hv with ⟨v0, hv0, v1, hv1, rfl⟩
    rw [Submodule.mem_span_singleton] at hv0 hv1
    rcases hv0 with ⟨a, rfl⟩; rcases hv1 with ⟨b, rfl⟩
    let r2 : ℝ := (x.1 0 + 1) ^ 2 + x.1 1 ^ 2
    have hx : 0 < (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 := x.2
    have hr : (r2 + 1)⁻¹ ≠ 0 := inv_ne_zero (by dsimp only [r2]; linarith)
    have hp : dlPush x (a • toT7 x (e7 2) + b • toT7 x (e7 3)) = a • dlF3 x.1 + b • dlF4 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have hproj := (dl_proj_decomp x ((-(b * (r2 + 1)⁻¹)) • e7 2 + a • e7 3) 0 0
      (w := a • dlW1 x.1 + (b * (r2 + 1)⁻¹) • dlW3 x.1)
      ((dl_mem_screenTransv_iff x _).mpr ⟨a, 0, b * (r2 + 1)⁻¹, by module⟩)).1
    have heq : dlPush x (toT7 x ((-(b * (r2 + 1)⁻¹)) • e7 2 + a • e7 3)) +
          ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
          (a • dlW1 x.1 + (b * (r2 + 1)⁻¹) • dlW3 x.1) =
        indefR12J₀ (dlPush x (a • toT7 x (e7 2) + b • toT7 x (e7 3))) := by
      have hp2 : dlPush x (toT7 x ((-(b * (r2 + 1)⁻¹)) • e7 2 + a • e7 3)) =
          (-(b * (r2 + 1)⁻¹)) • dlF3 x.1 + a • dlF4 := by
        change dlPush x ((-(b * (r2 + 1)⁻¹)) • toT7 x (e7 2) + a • toT7 x (e7 3)) = _
        rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
      rw [hp, hp2, map_add, map_smul, map_smul, (dl_J_rel x).2.2.2.2.1,
        (dl_J_rel x).2.2.2.2.2.1]
      dsimp only [r2]; simp only [zero_smul, add_zero]
      rw [smul_add, smul_add, smul_smul, smul_smul]; module
    intro h0
    simp only [indefR12J_toEndomorphism] at h0
    change dlLightlike.tanProj x (v12ToTangentV12 (dlMap x)
      (indefR12J₀ (dlPush x (a • toT7 x (e7 2) + b • toT7 x (e7 3))))) = 0 at h0
    rw [← heq, hproj] at h0
    have ha : a = 0 := by
      have h3 := congrFun (congrArg (fun u : TangentSpace 𝓘(ℝ, V7) x ↦ (ofT7 u).ofLp) h0) 3
      change ((-(b * (r2 + 1)⁻¹)) • e7 2 + a • e7 3) 3 = (0 : V7) 3 at h3
      simpa [e7_apply] using h3
    have hb : b = 0 := by
      have h2 := congrFun (congrArg (fun u : TangentSpace 𝓘(ℝ, V7) x ↦ (ofT7 u).ofLp) h0) 2
      change ((-(b * (r2 + 1)⁻¹)) • e7 2 + a • e7 3) 2 = (0 : V7) 2 at h2
      simp [e7_apply] at h2
      exact h2.resolve_right (fun h0 ↦ hr (by simp [h0]))
    exact hne (by simp [ha, hb])
  transvJ_ne_zero_of_mem_Dplus x {v} hv hne := by
    rcases Submodule.mem_sup.mp hv with ⟨v0, hv0, v1, hv1, rfl⟩
    rw [Submodule.mem_span_singleton] at hv0 hv1
    rcases hv0 with ⟨a, rfl⟩; rcases hv1 with ⟨b, rfl⟩
    let r2 : ℝ := (x.1 0 + 1) ^ 2 + x.1 1 ^ 2
    have hx : 0 < (x.1 0 + 1) ^ 2 + x.1 1 ^ 2 := x.2
    have hr : (r2 + 1)⁻¹ ≠ 0 := inv_ne_zero (by dsimp only [r2]; linarith)
    have hp : dlPush x (a • toT7 x (e7 2) + b • toT7 x (e7 3)) = a • dlF3 x.1 + b • dlF4 := by
      rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
    have hproj := (dl_proj_decomp x ((-(b * (r2 + 1)⁻¹)) • e7 2 + a • e7 3) 0 0
      (w := a • dlW1 x.1 + (b * (r2 + 1)⁻¹) • dlW3 x.1)
      ((dl_mem_screenTransv_iff x _).mpr ⟨a, 0, b * (r2 + 1)⁻¹, by module⟩)).2.2
    have heq : dlPush x (toT7 x ((-(b * (r2 + 1)⁻¹)) • e7 2 + a • e7 3)) +
          ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
          (a • dlW1 x.1 + (b * (r2 + 1)⁻¹) • dlW3 x.1) =
        indefR12J₀ (dlPush x (a • toT7 x (e7 2) + b • toT7 x (e7 3))) := by
      have hp2 : dlPush x (toT7 x ((-(b * (r2 + 1)⁻¹)) • e7 2 + a • e7 3)) =
          (-(b * (r2 + 1)⁻¹)) • dlF3 x.1 + a • dlF4 := by
        change dlPush x ((-(b * (r2 + 1)⁻¹)) • toT7 x (e7 2) + a • toT7 x (e7 3)) = _
        rw [dlPush_add, dlPush_smul, dlPush_smul, dlPush_e7, dlPush_e7]; rfl
      rw [hp, hp2, map_add, map_smul, map_smul, (dl_J_rel x).2.2.2.2.1,
        (dl_J_rel x).2.2.2.2.2.1]
      dsimp only [r2]; simp only [zero_smul, add_zero]
      rw [smul_add, smul_add, smul_smul, smul_smul]; module
    intro h0
    have h0' : (dlLightlike.screenTransvProj x
      (indefR12J.toEndomorphism (dlMap x)
        (mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap x (a • toT7 x (e7 2) + b • toT7 x (e7 3)))) :
      TangentSpace 𝓘(ℝ, V12) (dlMap x)) = 0 := congrArg Subtype.val h0
    simp only [indefR12J_toEndomorphism] at h0'
    change (dlLightlike.screenTransvProj x (v12ToTangentV12 (dlMap x)
      (indefR12J₀ (dlPush x (a • toT7 x (e7 2) + b • toT7 x (e7 3))))) :
      TangentSpace 𝓘(ℝ, V12) (dlMap x)) = 0 at h0'
    rw [← heq, hproj] at h0'
    let c : Fin 8 → ℝ := ![0, 0, 0, 0, 0, a, 0, b * (r2 + 1)⁻¹]
    have hsum : (0 : ℝ) • dlF1 x.1 + (0 : ℝ) • dlF2 x.1 +
        ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
        ∑ i : Fin 8, c i • dlFrame8 x.1 i = 0 := by
      rw [Fin.sum_univ_eight]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
        add_zero, zero_add]
      exact h0'
    have hu := (dl_decomp_unique x 0 0 0 0 c hsum).2.2.2.2
    have ha : a = 0 := hu 5
    have hb : b = 0 := (mul_eq_zero.mp (hu 7)).resolve_right hr
    exact hne (by simp [ha, hb])

theorem dlSASI_isProper : dlSASI.IsProper := fun x ↦ by
  refine ⟨⟨⟨toT7 x (e7 2), Submodule.mem_sup_left (Submodule.subset_span rfl)⟩, 0, fun h ↦ ?_⟩⟩
  have h2 := congrFun (congrArg (fun u : dlSASI.Dplus x ↦ (ofT7 u.1).ofLp) h) 2
  change e7 2 2 = (0 : V7) 2 at h2
  simp [e7_apply] at h2

theorem dlSASI_Dplus_eq (x : dlDomain) :
    dlSASI.Dplus x = Submodule.span ℝ {toT7 x (e7 2)} ⊔ Submodule.span ℝ {toT7 x (e7 3)} := rfl

theorem dlSASI_mu_eq (x : dlDomain) :
    dlSASI.mu x =
      Submodule.span ℝ {v12ToTangentV12 (dlMap x) (dlW1 x.1)} ⊔
        Submodule.span ℝ {v12ToTangentV12 (dlMap x) (dlW3 x.1)} := rfl

theorem dlSASI_ltr_eq (x : dlDomain) :
    dlLightlike.lightlikeTransversal x = dlLtr x := rfl

theorem dlSASI_screenTransversal_eq (x : dlDomain) :
    dlLightlike.screenTransversal x = dlScreenTransv x := rfl

private theorem dl_J_f3_eq (x : dlDomain) :
    indefR12J₀ (dlPush x (toT7 x (e7 2))) =
      dlPush x (toT7 x (e7 3)) + ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) + dlW1 x.1 := by
  have hp : dlPush x (toT7 x (e7 2)) = dlF3 x.1 := by rw [dlPush_e7]; rfl
  have hp4 : dlPush x (toT7 x (e7 3)) = dlF4 := by rw [dlPush_e7]; rfl
  rw [hp, hp4, (dl_J_rel x).2.2.2.2.1]; simp only [zero_smul, add_zero]

theorem dlSASI_tanJ_f3 (x : dlDomain) :
    dlSASI.tanJ x (toT7 x (e7 2)) = toT7 x (e7 3) := by
  rw [SASISubmanifold.tanJ_apply]
  simp only [indefR12J_toEndomorphism]
  change dlLightlike.tanProj x
    (v12ToTangentV12 (dlMap x) (indefR12J₀ (dlPush x (toT7 x (e7 2))))) = _
  rw [dl_J_f3_eq x]
  exact (dl_proj_decomp x (e7 3) 0 0 (w := dlW1 x.1)
    ((dl_mem_screenTransv_iff x _).mpr ⟨1, 0, 0, by simp⟩)).1

theorem dlSASI_transvJ_f3 (x : dlDomain) :
    dlSASI.transvJ x (toT7 x (e7 2)) = v12ToTangentV12 (dlMap x) (dlW1 x.1) := by
  rw [SASISubmanifold.transvJ_apply]
  simp only [indefR12J_toEndomorphism]
  change (dlLightlike.screenTransvProj x (v12ToTangentV12 (dlMap x)
    (indefR12J₀ (dlPush x (toT7 x (e7 2))))) : TangentSpace 𝓘(ℝ, V12) (dlMap x)) = _
  rw [dl_J_f3_eq x]
  exact (dl_proj_decomp x (e7 3) 0 0 (w := dlW1 x.1)
    ((dl_mem_screenTransv_iff x _).mpr ⟨1, 0, 0, by simp⟩)).2.2

theorem dlSASI_tanJ_f4 (x : dlDomain) :
    dlSASI.tanJ x (toT7 x (e7 3)) =
      (-((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹) • toT7 x (e7 2) := by
  rw [SASISubmanifold.tanJ_apply]
  simp only [indefR12J_toEndomorphism]
  let c := -((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹
  have hp : dlPush x (toT7 x (e7 3)) = dlF4 := by rw [dlPush_e7]; rfl
  have hp3 : dlPush x (toT7 x (c • e7 2)) = c • dlF3 x.1 := by
    change dlPush x (c • toT7 x (e7 2)) = _; rw [dlPush_smul, dlPush_e7]; rfl
  have heq : indefR12J₀ (dlPush x (toT7 x (e7 3))) =
      dlPush x (toT7 x (c • e7 2)) + ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
        (((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹ • dlW3 x.1) := by
    rw [hp, hp3, (dl_J_rel x).2.2.2.2.2.1]; simp only [c, zero_smul, add_zero]
  change dlLightlike.tanProj x
    (v12ToTangentV12 (dlMap x) (indefR12J₀ (dlPush x (toT7 x (e7 3))))) = _
  rw [heq]
  exact (dl_proj_decomp x (c • e7 2) 0 0 (w := ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹ • dlW3 x.1)
    ((dl_mem_screenTransv_iff x _).mpr
      ⟨0, 0, ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹, by simp⟩)).1

theorem dlSASI_transvJ_f4 (x : dlDomain) :
    dlSASI.transvJ x (toT7 x (e7 3)) =
      v12ToTangentV12 (dlMap x) (((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹ • dlW3 x.1) := by
  rw [SASISubmanifold.transvJ_apply]
  simp only [indefR12J_toEndomorphism]
  let c := -((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹
  have hp : dlPush x (toT7 x (e7 3)) = dlF4 := by rw [dlPush_e7]; rfl
  have hp3 : dlPush x (toT7 x (c • e7 2)) = c • dlF3 x.1 := by
    change dlPush x (c • toT7 x (e7 2)) = _; rw [dlPush_smul, dlPush_e7]; rfl
  have heq : indefR12J₀ (dlPush x (toT7 x (e7 3))) =
      dlPush x (toT7 x (c • e7 2)) + ((0 : ℝ) • dlN1 x.1 + (0 : ℝ) • dlN2 x.1) +
        (((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹ • dlW3 x.1) := by
    rw [hp, hp3, (dl_J_rel x).2.2.2.2.2.1]; simp only [c, zero_smul, add_zero]
  change (dlLightlike.screenTransvProj x (v12ToTangentV12 (dlMap x)
    (indefR12J₀ (dlPush x (toT7 x (e7 3))))) : TangentSpace 𝓘(ℝ, V12) (dlMap x)) = _
  rw [heq]
  exact (dl_proj_decomp x (c • e7 2) 0 0 (w := ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹ • dlW3 x.1)
    ((dl_mem_screenTransv_iff x _).mpr
      ⟨0, 0, ((x.1 0 + 1) ^ 2 + x.1 1 ^ 2 + 1)⁻¹, by simp⟩)).2.2

theorem dlGW_gauss_decomp (x : dlDomain)
    {X Y : Π y : dlDomain, TangentSpace 𝓘(ℝ, V7) y} (v : V7) (a b : ℝ) {w : V12}
    (hw : v12ToTangentV12 (dlMap x) w ∈ dlLightlike.screenTransversal x)
    (hD : tangentV12ToV12 ((flatAmbientDeriv dlMap dlMap_contMDiff).deriv
        (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap y (Y y)) X x) =
      dlPush x (toT7 x v) + (a • dlN1 x.1 + b • dlN2 x.1) + w) :
    let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov dlLightlike
      (flatAmbientDeriv dlMap dlMap_contMDiff) := {}
    GW.inducedConn X Y x = toT7 x v ∧
    (GW.hL X Y x : TangentSpace 𝓘(ℝ, V12) (dlMap x)) =
      a • v12ToTangentV12 (dlMap x) (dlN1 x.1) + b • v12ToTangentV12 (dlMap x) (dlN2 x.1) ∧
    (GW.hS X Y x : TangentSpace 𝓘(ℝ, V12) (dlMap x)) = v12ToTangentV12 (dlMap x) w := by
  intro GW
  have hw' : v12ToTangentV12 (dlMap x) w ∈ dlScreenTransv x := hw
  have hp := dl_proj_decomp x v a b hw'
  have hD' : (flatAmbientDeriv dlMap dlMap_contMDiff).deriv
      (fun y ↦ mfderiv 𝓘(ℝ, V7) 𝓘(ℝ, V12) dlMap y (Y y)) X x =
      v12ToTangentV12 (dlMap x)
        (dlPush x (toT7 x v) + (a • dlN1 x.1 + b • dlN2 x.1) + w) := hD
  refine ⟨?_, ?_, ?_⟩
  · change dlLightlike.tanProj x _ = _; rw [hD']; exact hp.1
  · change (dlLightlike.ltrProj x _ : TangentSpace 𝓘(ℝ, V12) (dlMap x)) = _
    rw [hD']; exact hp.2.1
  · change (dlLightlike.screenTransvProj x _ : TangentSpace 𝓘(ℝ, V12) (dlMap x)) = _
    rw [hD']; exact hp.2.2

theorem dlGW_weingarten_decomp (x : dlDomain)
    {Z : Π y : dlDomain, TangentSpace 𝓘(ℝ, V12) (dlMap y)}
    {X : Π y : dlDomain, TangentSpace 𝓘(ℝ, V7) y}
    (v : V7) (a b : ℝ) {w : V12}
    (hw : v12ToTangentV12 (dlMap x) w ∈ dlLightlike.screenTransversal x)
    (hD : tangentV12ToV12 ((flatAmbientDeriv dlMap dlMap_contMDiff).deriv Z X x) =
      dlPush x (toT7 x v) + (a • dlN1 x.1 + b • dlN2 x.1) + w) :
    let GW : PseudoRiemannian.LightlikeGaussWeingarten indefR12Cov dlLightlike
      (flatAmbientDeriv dlMap dlMap_contMDiff) := {}
    (GW.mixedTransvDL X Z x : TangentSpace 𝓘(ℝ, V12) (dlMap x)) =
      a • v12ToTangentV12 (dlMap x) (dlN1 x.1) + b • v12ToTangentV12 (dlMap x) (dlN2 x.1) := by
  intro GW
  have hw' : v12ToTangentV12 (dlMap x) w ∈ dlScreenTransv x := hw
  have hp := dl_proj_decomp x v a b hw'
  have hwg := GW.weingarten_screenTransversal Z X x
  have hD' : (flatAmbientDeriv dlMap dlMap_contMDiff).deriv Z X x =
      v12ToTangentV12 (dlMap x)
        (dlPush x (toT7 x v) + (a • dlN1 x.1 + b • dlN2 x.1) + w) := hD
  have hltr : (dlLightlike.ltrProj x
      ((flatAmbientDeriv dlMap dlMap_contMDiff).deriv Z X x) :
      TangentSpace 𝓘(ℝ, V12) (dlMap x)) =
      a • v12ToTangentV12 (dlMap x) (dlN1 x.1) + b • v12ToTangentV12 (dlMap x) (dlN2 x.1) := by
    rw [hD']; exact hp.2.1
  have hwg' : (dlLightlike.ltrProj x
      ((flatAmbientDeriv dlMap dlMap_contMDiff).deriv Z X x) :
      TangentSpace 𝓘(ℝ, V12) (dlMap x)) =
      (GW.mixedTransvDL X Z x : TangentSpace 𝓘(ℝ, V12) (dlMap x)) := by
    rw [hwg, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_neg, Submodule.coe_neg,
      dlLightlike.ltrProj_mfderiv, neg_zero, zero_add,
      dlLightlike.ltrProj_of_mem_ltr x (GW.mixedTransvDL_mem_ltr X Z x),
      dlLightlike.ltrProj_of_mem_screenTransversal x
        (GW.connScreen_mem_screenTransversal Z X x),
      add_zero]
  exact hwg'.symm.trans hltr

end Papers.arxiv_2210_04509
