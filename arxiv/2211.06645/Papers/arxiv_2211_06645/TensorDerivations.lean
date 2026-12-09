module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arezoo Zohrabi, Pasha Zusmanovich, "A
   δ-first Whitehead Lemma", arXiv:2211.06645, https://arxiv.org/abs/2211.06645, DOI:
   https://doi.org/10.1016/j.jalgebra.2020.12.040. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Module
public import PaperLib.Algebra.Lie.ProdIrreducible

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Section 2 (Lemma 3): Tensor-Product Factorizations of $\delta$-Derivations

Intermediate structural results used in the proof of Lemma 3 (lines 286–333 of `main.tex`) of
Arezoo Zohrabi and Pasha Zusmanovich, *"A $\delta$-first Whitehead Lemma"* (`arXiv:2211.06645v2`,
*J. Algebra* **573** (2021), 476–491):

1. Factoring $\delta$-derivations into external tensor products:
   `derDeltaPullbackInlEquiv` ($\mathrm{Der}_\delta(L_1, V_1 \boxtimes V_2) \simeq
   \mathrm{Der}_\delta(L_1, V_1) \otimes V_2$) and `derDeltaPullbackInrEquiv`
   ($\mathrm{Der}_\delta(L_2, V_1 \boxtimes V_2) \simeq V_1 \otimes \mathrm{Der}_\delta(L_2, V_2)$).
2. Compatibility and vanishing of non-invariant tensor components when $L_1, L_2$ are perfect and
   $\delta \neq 1$: `ExtCompat`, `non_inv_right_eq_zero`, `non_inv_left_eq_zero`, and
   `compat_inv_of_maxTriv`.

## Main declarations

`derDeltaPullbackInlEquiv`, `derDeltaPullbackInrEquiv`, `ExtCompat`, `non_inv_right_eq_zero`,
`non_inv_left_eq_zero`, `compat_inv_of_maxTriv`.
-/

public section

open scoped TensorProduct
namespace Papers.arxiv_2211_06645

section BinaryTensor
variable (K L₁ L₂ V₁ V₂ : Type*) [Field K]
  [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
  [AddCommGroup V₁] [Module K V₁] [LieRingModule L₁ V₁] [LieModule K L₁ V₁]
  [AddCommGroup V₂] [Module K V₂] [LieRingModule L₂ V₂] [LieModule K L₂ V₂]

private noncomputable def coordRightLieHom {ι₂ : Type*} [DecidableEq ι₂]
    (b₂ : Module.Basis ι₂ K V₂) (j : ι₂) :
    LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂) →ₗ⁅K,L₁⁆ V₁ where
  toFun t := ((TensorProduct.finsuppScalarRight K K V₁ ι₂)
    ((TensorProduct.congr (LinearEquiv.refl K V₁) b₂.repr)
      (LieModule.equivTensorProduct K V₁ V₂
        (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂) t)))) j
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' {x₁ t} := by
    simp only [LieModule.Pullback.equiv_lie, LieHom.inl_apply]
    generalize LieModule.Pullback.equiv (LieHom.inl K L₁ L₂) t = s
    refine LieModule.ExtTensor.induction_on s (by simp) (fun _ _ ↦ by simp [lie_smul])
      (fun _ _ ha hb ↦ by simp only [lie_add, map_add, Finsupp.add_apply, ha, hb])

private lemma coordRightLieHom_extTmul {ι₂ : Type*} [DecidableEq ι₂]
    (b₂ : Module.Basis ι₂ K V₂) (j : ι₂) (v₁ : V₁) (v₂ : V₂) :
    coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j
      ((LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm (LieModule.extTmul K v₁ v₂)) =
      b₂.repr v₂ j • v₁ := by simp [coordRightLieHom]

private def insertRightLieHom (v₂ : V₂) :
    V₁ →ₗ⁅K,L₁⁆ LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂) where
  toFun v₁ := (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm (LieModule.extTmul K v₁ v₂)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_lie' := by
    intro _ _; apply (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).injective; simp

/-- **Lemma 3 (left tensor factorization)**: for a finite-dimensional `L₂`-module `V₂`,
`Der_δ(L₁, V₁ ⊠ V₂)` is `K`-linearly equivalent to `Der_δ(L₁, V₁) ⊗ V₂`. -/
noncomputable def derDeltaPullbackInlEquiv [FiniteDimensional K V₂] (δ : K) :
    LieModule.deltaDerivationSubmodule K L₁
      (LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂)) δ ≃ₗ[K]
      LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] V₂ :=
  let b₂ := Module.finBasis K V₂
  let toF :
      LieModule.deltaDerivationSubmodule K L₁
        (LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂)) δ →ₗ[K]
        LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] V₂ :=
    { toFun := fun Δ₁ ↦ ∑ j : Fin (Module.finrank K V₂),
        (LieModule.deltaDerivationSubmoduleMapRange
          (coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j) δ Δ₁) ⊗ₜ[K] b₂ j
      map_add' _ _ := by simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [map_smul, TensorProduct.smul_tmul', RingHom.id_apply, Finset.smul_sum] }
  let invF :
      LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] V₂ →ₗ[K]
        LieModule.deltaDerivationSubmodule K L₁
          (LieModule.Pullback (LieHom.inl K L₁ L₂) (LieModule.ExtTensor K V₁ V₂)) δ :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun D₁ v₂ ↦
        LieModule.deltaDerivationSubmoduleMapRange (insertRightLieHom K L₁ L₂ V₁ V₂ v₂) δ D₁)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp [insertRightLieHom]))
      (fun _ _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ by simp [insertRightLieHom])))
  LinearEquiv.ofLinearMap toF invF
    (TensorProduct.ext' fun D₁ v₂ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply]
      have hterm (j : Fin (Module.finrank K V₂)) :
          LieModule.deltaDerivationSubmoduleMapRange (coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j) δ
            (LieModule.deltaDerivationSubmoduleMapRange
              (insertRightLieHom K L₁ L₂ V₁ V₂ v₂) δ D₁) = b₂.repr v₂ j • D₁ :=
        Subtype.ext (LinearMap.ext fun _ ↦ by simp [insertRightLieHom, coordRightLieHom_extTmul])
      calc ∑ j, (LieModule.deltaDerivationSubmoduleMapRange
              (coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j) δ
              (LieModule.deltaDerivationSubmoduleMapRange
                (insertRightLieHom K L₁ L₂ V₁ V₂ v₂) δ D₁)) ⊗ₜ[K] b₂ j
          = ∑ j, (b₂.repr v₂ j • D₁) ⊗ₜ[K] b₂ j := by simp_rw [hterm]
        _ = ∑ j, D₁ ⊗ₜ[K] (b₂.repr v₂ j • b₂ j) :=
              Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
        _ = D₁ ⊗ₜ[K] (∑ j, b₂.repr v₂ j • b₂ j) := (TensorProduct.tmul_sum _ _ _).symm
        _ = D₁ ⊗ₜ[K] v₂ := by rw [b₂.sum_repr])
    (LinearMap.ext fun Δ₁ ↦ Subtype.ext (LinearMap.ext fun x₁ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, map_sum,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, Submodule.coe_sum, LinearMap.sum_apply,
        LieModule.deltaDerivationSubmoduleMapRange_apply, insertRightLieHom,
        LieModuleHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      apply (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).injective
      simp only [map_sum, LinearEquiv.apply_symm_apply]
      have hterm_eval (j : Fin (Module.finrank K V₂)) (t : LieModule.ExtTensor K V₁ V₂) :
          coordRightLieHom K L₁ L₂ V₁ V₂ b₂ j
            ((LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm t) =
            ((TensorProduct.finsuppScalarRight K K V₁ (Fin (Module.finrank K V₂)))
              ((TensorProduct.congr (LinearEquiv.refl K V₁) b₂.repr)
                (LieModule.equivTensorProduct K V₁ V₂ t))) j := by simp [coordRightLieHom]
      have hrewrite : Δ₁.1 x₁ = (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm
          (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂) (Δ₁.1 x₁)) :=
        (LinearEquiv.symm_apply_apply _ _).symm
      rw [hrewrite]; generalize LieModule.Pullback.equiv (LieHom.inl K L₁ L₂) (Δ₁.1 x₁) = t
      simp_rw [hterm_eval]
      induction t using LieModule.ExtTensor.induction_on with
      | zero => simp
      | tmul v₁ v₂ =>
        simp only [LieModule.equivTensorProduct_extTmul, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply, TensorProduct.finsuppScalarRight_apply_tmul_apply, map_smul,
          LinearMap.smul_apply, LinearEquiv.apply_symm_apply]
        simp_rw [← map_smul (LieModule.extTmul K v₁)]
        rw [← map_sum (LieModule.extTmul K v₁), b₂.sum_repr]
      | add a b ha hb =>
        simp only [map_add, Finsupp.add_apply, LinearMap.add_apply,
          Finset.sum_add_distrib, ha, hb]))

/-- **Lemma 3 (right tensor factorization)**: for a finite-dimensional `L₁`-module `V₁`,
`Der_δ(L₂, V₁ ⊠ V₂)` is `K`-linearly equivalent to `V₁ ⊗ Der_δ(L₂, V₂)`. -/
noncomputable def derDeltaPullbackInrEquiv [FiniteDimensional K V₁] (δ : K) :
    LieModule.deltaDerivationSubmodule K L₂
      (LieModule.Pullback (LieHom.inr K L₁ L₂) (LieModule.ExtTensor K V₁ V₂)) δ ≃ₗ[K]
      V₁ ⊗[K] LieModule.deltaDerivationSubmodule K L₂ V₂ δ :=
  let eL : L₂ ≃ₗ⁅K⁆ L₂ := LieEquiv.refl
  let eMod :
      LieModule.Pullback (LieHom.inr K L₁ L₂) (LieModule.ExtTensor K V₁ V₂) ≃ₗ[K]
        LieModule.Pullback (LieHom.inl K L₂ L₁) (LieModule.ExtTensor K V₂ V₁) :=
    (LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)).trans <|
      (LieModule.equivTensorProduct K V₁ V₂).trans <|
        (TensorProduct.comm K V₁ V₂).trans <|
          (LieModule.equivTensorProduct K V₂ V₁).symm.trans
            (LieModule.Pullback.equiv (LieHom.inl K L₂ L₁)).symm
  (LieModule.deltaDerivationSubmoduleCongr eL eMod (fun x₂ t ↦ by
    apply (LieModule.Pullback.equiv (LieHom.inl K L₂ L₁)).injective
    simp only [eMod, eL, LinearEquiv.trans_apply, LieModule.Pullback.equiv_lie,
      LieHom.inr_apply, LieHom.inl_apply, LieEquiv.refl_apply]
    generalize LieModule.Pullback.equiv (LieHom.inr K L₁ L₂) t = s
    have hs : s = (LieModule.equivTensorProduct K V₁ V₂).symm
        (LieModule.equivTensorProduct K V₁ V₂ s) := (LinearEquiv.symm_apply_apply _ _).symm
    rw [hs]; generalize LieModule.equivTensorProduct K V₁ V₂ s = z
    induction z using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      simp [LieModule.equivTensorProduct_symm_tmul, LieModule.lie_extTmul, add_comm]
    | add a b ha hb => simp [map_add, lie_add, ha, hb]) δ).trans
    ((derDeltaPullbackInlEquiv K L₂ L₁ V₂ V₁ δ).trans (TensorProduct.comm K _ V₁))

private lemma derDeltaPullbackInlEquiv_symm_tmul [FiniteDimensional K V₂] (δ : K)
    (D₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ) (v₂ : V₂) (x₁ : L₁) :
    ((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm (D₁ ⊗ₜ[K] v₂)).1 x₁ =
      (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)).symm (LieModule.extTmul K (D₁.1 x₁) v₂) := rfl

private lemma derDeltaPullbackInrEquiv_symm_tmul [FiniteDimensional K V₁] (δ : K)
    (v₁ : V₁) (D₂ : LieModule.deltaDerivationSubmodule K L₂ V₂ δ) (x₂ : L₂) :
    ((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm (v₁ ⊗ₜ[K] D₂)).1 x₂ =
      (LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)).symm
        (LieModule.extTmul K v₁ (D₂.1 x₂)) := by
  apply (LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)).injective
  simp [derDeltaPullbackInrEquiv, derDeltaPullbackInlEquiv_symm_tmul]

private lemma linearIndependent_family_annihilate_zero {K' α M : Type*} [Field K']
    [AddCommGroup M] [Module K' M] :
    ∀ {d : ℕ} {φ : Fin d → (α → K')}, LinearIndependent K' φ →
      ∀ {m : Fin d → M}, (∀ p : α, ∑ b : Fin d, φ b p • m b = 0) → ∀ b₀ : Fin d, m b₀ = 0
  | 0, _, _, _, _, b₀ => Fin.elim0 b₀
  | d + 1, φ, hφ, m, hsum, b₀ => by
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : α, φ (Fin.last d) p₀ ≠ 0 := by
      by_contra h; push Not at h; exact hφ.ne_zero (Fin.last d) (funext h)
    let c : Fin d → K' := fun i ↦ φ i.castSucc p₀ / φ (Fin.last d) p₀
    let ψ : Fin d → (α → K') := fun i p ↦ φ i.castSucc p - c i * φ (Fin.last d) p
    have hψ : LinearIndependent K' ψ := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      let a' : Fin (d + 1) → K' := Fin.snoc a (-∑ i : Fin d, a i * c i)
      have ha' : ∑ b : Fin (d + 1), a' b • φ b = 0 := by
        ext p; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fin.sum_univ_castSucc, a', Fin.snoc_castSucc, Fin.snoc_last]
        have hp := congrFun ha p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ψ, mul_sub,
          Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at hp
        simpa [neg_mul, sub_eq_add_neg] using hp
      intro i; simpa [a'] using Fintype.linearIndependent_iff.mp hφ a' ha' i.castSucc
    have hm_last : m (Fin.last d) = -∑ i : Fin d, c i • m i.castSucc := by
      have h1 := congrArg (fun v : M ↦ (φ (Fin.last d) p₀)⁻¹ • v) (hsum p₀)
      rw [Fin.sum_univ_castSucc, smul_add, smul_zero, inv_smul_smul₀ hp₀, Finset.smul_sum] at h1
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [c, div_eq_inv_mul, smul_smul] using h1
    have hsum' : ∀ p : α, ∑ i : Fin d, ψ i p • m i.castSucc = 0 := fun p ↦ by
      have h0 := hsum p
      rw [Fin.sum_univ_castSucc, hm_last, smul_neg, Finset.smul_sum, ← sub_eq_add_neg] at h0
      simp only [ψ, sub_smul, Finset.sum_sub_distrib]
      simpa only [smul_smul, mul_comm (φ (Fin.last d) p)] using h0
    have hm_cast := linearIndependent_family_annihilate_zero hψ hsum'
    exact Fin.lastCases (by simp [hm_last, hm_cast]) hm_cast b₀

private lemma finsupp_finset_sum_apply {ι α R : Type*} [Semiring R] (s : Finset ι)
    (g : ι → α →₀ R) (a : α) : (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

/-- Compatibility condition between components `u₁ ∈ Der_δ(L₁, V₁) ⊗ W₂` and
`u₂ ∈ W₁ ⊗ Der_δ(L₂, V₂)` arising from Lemma 2 applied to `V₁ ⊠ V₂`. -/
abbrev ExtCompat [FiniteDimensional K V₁] [FiniteDimensional K V₂] (δ : K)
    {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (u₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] W₂)
    (u₂ : W₁ ⊗[K] LieModule.deltaDerivationSubmodule K L₂ V₂ δ) : Prop :=
  ∀ (x₁ : L₁) (x₂ : L₂),
    ⁅(x₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
      (((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map W₁.subtype LinearMap.id u₂)).1 x₂)⁆ =
    ⁅((0 : L₁), x₂), LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
      (((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map LinearMap.id W₂.subtype u₁)).1 x₁)⁆

/-- Vanishing of the right non-invariant tensor component `u₁` when `L₁` is perfect and `δ ≠ 1`. -/
lemma non_inv_right_eq_zero [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (hL₁ : LieAlgebra.derivedSeries K L₁ 1 = ⊤) {δ : K} (hδ : δ ≠ 1)
    {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (hW₂ : IsCompl (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule W₂)
    (u₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] W₂)
    (u₂ : W₁ ⊗[K] LieModule.deltaDerivationSubmodule K L₂ V₂ δ)
    (hcompat : ExtCompat K L₁ L₂ V₁ V₂ δ u₁ u₂) : u₁ = 0 := by
  have _ : FiniteDimensional K W₁ := FiniteDimensional.of_injective W₁.subtype Subtype.val_injective
  have _ : FiniteDimensional K W₂ := FiniteDimensional.of_injective W₂.subtype Subtype.val_injective
  let bW₁ := Module.finBasis K W₁; let bW₂ := Module.finBasis K W₂
  let bV₁ := Module.finBasis K V₁; let bV₂ := Module.finBasis K V₂
  let D₁Space := LieModule.deltaDerivationSubmodule K L₁ V₁ δ
  let D₂Space := LieModule.deltaDerivationSubmodule K L₂ V₂ δ
  let e1 := derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ
  let e2 := derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ
  let eCoordR := (TensorProduct.congr (LinearEquiv.refl K D₁Space) bW₂.repr).trans
    (TensorProduct.finsuppScalarRight K K D₁Space _)
  let A₁ : Fin (Module.finrank K W₂) → D₁Space := fun b ↦ eCoordR u₁ b
  have hu₁ : u₁ = ∑ b, A₁ b ⊗ₜ[K] bW₂ b := by
    apply eCoordR.injective; ext b; simp [eCoordR, A₁, Finsupp.single_apply]
  let eCoordL := (TensorProduct.congr bW₁.repr (LinearEquiv.refl K D₂Space)).trans
    (TensorProduct.finsuppScalarLeft K D₂Space _)
  let B₂ : Fin (Module.finrank K W₁) → D₂Space := fun a ↦ eCoordL u₂ a
  have hu₂ : u₂ = ∑ a, bW₁ a ⊗ₜ[K] B₂ a := by
    apply eCoordL.injective; ext a; simp [eCoordL, B₂, Finsupp.single_apply]
  have hLHS_eval (x₂ : L₂) :
      LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
        ((e2.symm (TensorProduct.map W₁.subtype LinearMap.id (∑ a, bW₁ a ⊗ₜ[K] B₂ a))).1 x₂) =
        ∑ a, LieModule.extTmul K (bW₁ a : V₁) ((B₂ a).1 x₂) := by
    simp only [e2, map_sum, TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
      Submodule.coe_sum, LinearMap.sum_apply, derDeltaPullbackInrEquiv_symm_tmul,
      LinearEquiv.apply_symm_apply]
  have hRHS_eval (x₁ : L₁) :
      LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
        ((e1.symm (TensorProduct.map LinearMap.id W₂.subtype (∑ b, A₁ b ⊗ₜ[K] bW₂ b))).1 x₁) =
        ∑ b, LieModule.extTmul K ((A₁ b).1 x₁) (bW₂ b : V₂) := by
    simp only [e1, map_sum, TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
      Submodule.coe_sum, LinearMap.sum_apply, derDeltaPullbackInlEquiv_symm_tmul,
      LinearEquiv.apply_symm_apply]
  let φ : Fin (Module.finrank K W₂) → (L₂ × Fin (Module.finrank K V₂) → K) :=
    fun b q ↦ bV₂.repr ⁅q.1, (bW₂ b : V₂)⁆ q.2
  have hφ : LinearIndependent K φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hlin_comb : ∀ x₂ : L₂, ⁅x₂, ((∑ b, c b • bW₂ b : W₂) : V₂)⁆ = 0 := fun x₂ ↦ by
      apply bV₂.repr.injective; ext k
      have hck := congrFun hc (x₂, k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, φ] at hck
      rw [Submodule.coe_sum, lie_sum, map_sum, finsupp_finset_sum_apply, map_zero,
        Finsupp.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_) hck
      rw [Submodule.coe_smul_of_tower, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hmem : ((∑ b, c b • bW₂ b : W₂) : V₂) ∈
        (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule :=
      (LieModule.mem_maxTrivSubmodule K L₂ V₂ _).mpr hlin_comb
    have hbot : (∑ b, c b • bW₂ b : W₂) = 0 := by
      have hinf : ((∑ b, c b • bW₂ b : W₂) : V₂) ∈
          (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule ⊓ W₂ := ⟨hmem, Submodule.coe_mem _⟩
      rw [hW₂.inf_eq_bot, Submodule.mem_bot] at hinf; exact Subtype.ext hinf
    exact Fintype.linearIndependent_iff.mp bW₂.linearIndependent c hbot
  have hA₁ : ∀ b, A₁ b = 0 := by
    refine linearIndependent_family_annihilate_zero hφ fun ⟨x₂, k⟩ ↦ ?_
    refine Subtype.ext (LinearMap.ext fun x₁ ↦ ?_)
    let D₁' : L₁ →ₗ[K] V₁ := ∑ b, φ b (x₂, k) • (A₁ b).1
    have hD₁'_delta : LieModule.IsDeltaDerivation δ D₁' := by
      have hmem : D₁' ∈ D₁Space := by simpa [D₁'] using (∑ b, φ b (x₂, k) • A₁ b : D₁Space).2
      exact LieModule.mem_deltaDerivationSubmodule_iff.mp hmem
    let u₁_vec : V₁ := ∑ a, (bV₂.repr ((B₂ a).1 x₂) k) • (bW₁ a : V₁)
    have hD₁'_eq_inner : D₁' = LieModule.innerDeltaDerivation K L₁ u₁_vec := by
      refine LinearMap.ext fun y₁ ↦ bV₁.repr.injective (Finsupp.ext fun i₀ ↦ ?_)
      let proj : LieModule.ExtTensor K V₁ V₂ →ₗ[K] K := (TensorProduct.lid K K).toLinearMap.comp
        ((TensorProduct.map (bV₁.coord i₀) (bV₂.coord k)).comp
          (LieModule.equivTensorProduct K V₁ V₂).toLinearMap)
      have hproj_tmul (v₁ : V₁) (v₂ : V₂) :
          proj (LieModule.extTmul K v₁ v₂) = bV₁.repr v₁ i₀ * bV₂.repr v₂ k := by
        simp [proj, Module.Basis.coord_apply]
      have hcy : ∑ b, (bV₂.repr ⁅x₂, (bW₂ b : V₂)⁆ k) * (bV₁.repr ((A₁ b).1 y₁) i₀) =
          ∑ a, (bV₂.repr ((B₂ a).1 x₂) k) * (bV₁.repr ⁅y₁, (bW₁ a : V₁)⁆ i₀) := by
        have hcy0 := congrArg proj (hcompat y₁ x₂)
        rw [hu₁, hu₂, hLHS_eval x₂, hRHS_eval y₁, lie_sum, lie_sum, map_sum, map_sum] at hcy0
        simp only [LieModule.lie_extTmul, zero_lie, map_zero, LinearMap.zero_apply,
          zero_add, add_zero, hproj_tmul] at hcy0
        exact (Finset.sum_congr rfl fun b _ ↦ mul_comm _ _).trans
          (hcy0.symm.trans (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _))
      dsimp only [D₁', u₁_vec, LieModule.innerDeltaDerivation_apply]
      rw [LinearMap.sum_apply, map_sum, finsupp_finset_sum_apply,
        lie_sum, map_sum, finsupp_finset_sum_apply]
      simp_rw [LinearMap.smul_apply, map_smul, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact hcy
    have hD₁'_zero : D₁' = 0 :=
      hD₁'_delta.eq_zero_of_isDeltaDerivation_of_isDeltaDerivation_one_of_ne hL₁ hδ
        (hD₁'_eq_inner ▸ LieModule.isDeltaDerivation_one_innerDeltaDerivation u₁_vec)
    simpa [D₁'] using LinearMap.congr_fun hD₁'_zero x₁
  rw [hu₁]; simp [hA₁]

/-- Vanishing of the left non-invariant tensor component `u₂` when `L₂` is perfect and `δ ≠ 1`. -/
lemma non_inv_left_eq_zero [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (hL₂ : LieAlgebra.derivedSeries K L₂ 1 = ⊤) {δ : K} (hδ : δ ≠ 1)
    {W₁ : Submodule K V₁} {W₂ : Submodule K V₂}
    (hW₁ : IsCompl (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule W₁)
    (u₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K] W₂)
    (u₂ : W₁ ⊗[K] LieModule.deltaDerivationSubmodule K L₂ V₂ δ)
    (hcompat : ExtCompat K L₁ L₂ V₁ V₂ δ u₁ u₂) : u₂ = 0 := by
  let swapExt : LieModule.ExtTensor K V₁ V₂ ≃ₗ[K] LieModule.ExtTensor K V₂ V₁ :=
    (LieModule.equivTensorProduct K V₁ V₂).trans
      ((TensorProduct.comm K V₁ V₂).trans (LieModule.equivTensorProduct K V₂ V₁).symm)
  let u₁' := (TensorProduct.comm K _ W₂) u₁; let u₂' := (TensorProduct.comm K W₁ _) u₂
  have hcompat' : ExtCompat K L₂ L₁ V₂ V₁ δ u₂' u₁' := fun x₂ x₁ ↦ by
    have hL_eq : LieModule.Pullback.equiv (LieHom.inr K L₂ L₁)
        (((derDeltaPullbackInrEquiv K L₂ L₁ V₂ V₁ δ).symm
          (TensorProduct.map W₂.subtype LinearMap.id u₁')).1 x₁) =
        swapExt (LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
          (((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm
            (TensorProduct.map LinearMap.id W₂.subtype u₁)).1 x₁)) := by
      clear hcompat; induction u₁ using TensorProduct.inductionOn with
      | tmul D₁ w₂ => simp [swapExt, u₁', derDeltaPullbackInrEquiv_symm_tmul,
          derDeltaPullbackInlEquiv_symm_tmul]
      | add a b ha hb =>
        simp only [u₁', map_add, Submodule.coe_add, LinearMap.add_apply]; rw [ha, hb]
    have hR_eq : LieModule.Pullback.equiv (LieHom.inl K L₂ L₁)
        (((derDeltaPullbackInlEquiv K L₂ L₁ V₂ V₁ δ).symm
          (TensorProduct.map LinearMap.id W₁.subtype u₂')).1 x₂) =
        swapExt (LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
          (((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm
            (TensorProduct.map W₁.subtype LinearMap.id u₂)).1 x₂)) := by
      clear hcompat; induction u₂ using TensorProduct.inductionOn with
      | tmul w₁ D₂ => simp [swapExt, u₂', derDeltaPullbackInrEquiv_symm_tmul,
          derDeltaPullbackInlEquiv_symm_tmul]
      | add a b ha hb =>
        simp only [u₂', map_add, Submodule.coe_add, LinearMap.add_apply]; rw [ha, hb]
    have hswap_lie : ∀ (y₁ : L₁) (y₂ : L₂) (t : LieModule.ExtTensor K V₁ V₂),
        swapExt ⁅(y₁, y₂), t⁆ = ⁅(y₂, y₁), swapExt t⁆ := fun y₁ y₂ t ↦ by
      induction t using LieModule.ExtTensor.induction_on with
      | zero => simp [swapExt]
      | tmul v₁ v₂ => simp [swapExt, LieModule.lie_extTmul, add_comm]
      | add a b ha hb => simp only [lie_add, map_add]; rw [ha, hb]
    rw [hL_eq, hR_eq, ← hswap_lie, ← hswap_lie]; exact congrArg swapExt (hcompat x₁ x₂).symm
  have hu₂'0 := non_inv_right_eq_zero K L₂ L₁ V₂ V₁ hL₂ hδ hW₁ u₂' u₁' hcompat'
  exact (TensorProduct.comm K W₁ _).injective (hu₂'0.trans (map_zero _).symm)

/-- Invariant tensor components automatically satisfy the Lemma 2 compatibility equation. -/
lemma compat_inv_of_maxTriv [FiniteDimensional K V₁] [FiniteDimensional K V₂] (δ : K)
    (q₁ : LieModule.deltaDerivationSubmodule K L₁ V₁ δ ⊗[K]
      (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule)
    (q₂ : (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule ⊗[K]
      LieModule.deltaDerivationSubmodule K L₂ V₂ δ) (x₁ : L₁) (x₂ : L₂) :
    ⁅(x₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
      (((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule.subtype
          LinearMap.id q₂)).1 x₂)⁆ =
    ⁅((0 : L₁), x₂), LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
      (((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map LinearMap.id
          (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule.subtype q₁)).1 x₁)⁆ := by
  have hLHS : ⁅(x₁, (0 : L₂)), LieModule.Pullback.equiv (LieHom.inr K L₁ L₂)
      (((derDeltaPullbackInrEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map (LieModule.maxTrivSubmodule K L₁ V₁).toSubmodule.subtype
          LinearMap.id q₂)).1 x₂)⁆ = 0 := by
    induction q₂ using TensorProduct.inductionOn with
    | tmul m₁ D₂ =>
      have hm₁ := (LieModule.mem_maxTrivSubmodule K L₁ V₁ (m₁ : V₁)).mp m₁.2 x₁
      rw [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
        derDeltaPullbackInrEquiv_symm_tmul, LinearEquiv.apply_symm_apply]; simp [hm₁]
    | add _ _ ha hb =>
      simp only [map_add, Submodule.coe_add, LinearMap.add_apply, lie_add, ha, hb, add_zero]
  have hRHS : ⁅((0 : L₁), x₂), LieModule.Pullback.equiv (LieHom.inl K L₁ L₂)
      (((derDeltaPullbackInlEquiv K L₁ L₂ V₁ V₂ δ).symm
        (TensorProduct.map LinearMap.id
          (LieModule.maxTrivSubmodule K L₂ V₂).toSubmodule.subtype q₁)).1 x₁)⁆ = 0 := by
    induction q₁ using TensorProduct.inductionOn with
    | tmul D₁ m₂ =>
      have hm₂ := (LieModule.mem_maxTrivSubmodule K L₂ V₂ (m₂ : V₂)).mp m₂.2 x₂
      rw [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_apply,
        derDeltaPullbackInlEquiv_symm_tmul, LinearEquiv.apply_symm_apply]; simp [hm₂]
    | add _ _ ha hb =>
      simp only [map_add, Submodule.coe_add, LinearMap.add_apply, lie_add, ha, hb, add_zero]
  exact hLHS.trans hRHS.symm

end BinaryTensor
end Papers.arxiv_2211_06645
