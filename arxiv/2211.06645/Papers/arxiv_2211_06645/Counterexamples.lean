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

public import Papers.arxiv_2211_06645.Auxiliary
public import Papers.arxiv_2211_06645.Sl2Case
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Radical

/-!
# Source Discrepancies and Formal Counterexamples

This module formalizes compiling Lean 4 counterexamples on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers for three statement discrepancies and three infinite-dimensional finiteness
obstructions in Arezoo Zohrabi and Pasha Zusmanovich, *"A $\delta$-first Whitehead Lemma"*
(`arXiv:2211.06645v1`, *J. Algebra* **573** (2021), 476–491), under standard Lean axioms:

1. **Counterexample 1 (`lemma_u_dim_le_three_counterexample`, Lemma 8,
   line 450)**:
   Lemma 8 asserts that if a nonzero $\delta$-derivation $D : \mathfrak{g} \to V$ from a
   finite-dimensional simple Lie algebra $\mathfrak{g}$ over an algebraically closed field of
   characteristic zero into a finite-dimensional irreducible $\mathfrak{g}$-module $V$ satisfies
   $e_\alpha \bullet v = 0$ and $D(e_\alpha) = 0$ for some $v \neq 0$, some root $\beta$, and all
   roots $\alpha \neq \beta$, then $\mathfrak{g} \simeq \mathfrak{sl}(2)$ and $\dim V \le 3$.
   While $\mathfrak{g} \simeq \mathfrak{sl}(2)$ holds unconditionally (proved in
   `nonempty_lieEquiv_slFinTwo_of_root_vanishing`), the bound $\dim V \le 3$ fails for
   $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$, $V = V(3)$ ($\dim V = 4$),
   $\delta = -2/3$, $D = D^{(1)}$ (mapping $f \mapsto v_0$ and $e, h \mapsto 0$), $v = v_0$, and
   $\beta = -\alpha$, because $f^3 \bullet v_0 = 6 v_3 \neq 0$.

2. **Counterexample 2 (`mainTheorem_derOne_equiv_V_counterexample`, Main Theorem item (i),
   line 111)**:
   Item (i) of the Main Theorem states that when $\delta = 1$ and $\mathrm{Der}_1(\mathfrak{g}, V)$
   is nonzero, $\mathrm{Der}_1(\mathfrak{g}, V) \simeq V$. By Whitehead's First Lemma, the space of
   inner derivations is instead isomorphic to $V / V^{\mathfrak{g}}$. Over
   $\overline{\mathbb{Q}}$ with $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$ and
   $V = V(2) \times V(0)$, $\dim \mathrm{Der}_1(\mathfrak{g}, V) = 3 \neq 4 = \dim V$, so
   $\mathrm{Der}_1(\mathfrak{g}, V)$ is nontrivial yet not linearly isomorphic to $V$.

3. **Counterexample 3 (`mainTheorem_nonvanishing_item_ii_counterexample`, Main Theorem item (ii),
   lines 114–120)**:
   Literal item (ii) states that for $\delta \neq 1$, $\mathrm{Der}_\delta(\mathfrak{g}, V) \neq 0$
   iff $\delta \in \{-2/n \mid n \ge 1\} \cup \{2/(n+2) \mid n \ge 3\} \cup \{1/2\}$ and every
   irreducible summand of $V$ is nontrivial over a unique simple summand of $\mathfrak{g}$.
   Over $\overline{\mathbb{Q}}$ with $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$ and
   $\delta = 1/2$, both directions fail: for $V_1 = V(2) \times V(0)$,
   $\dim \mathrm{Der}_{1/2}(\mathfrak{g}, V_1) = 1$ even though every irreducible direct-sum
   decomposition of $V_1$ contains a trivial summand; conversely, $V_2 = V(1)$ is a single
   nontrivial irreducible $\mathfrak{sl}_2$-module yet $\mathrm{Der}_{1/2}(\mathfrak{g}, V_2) = 0$.

4. **Counterexample 4 (`lemma_abelian_infinite_counterexample`, Lemma 7, lines 393–398)**:
   When neither the abelian Lie algebra $H$ nor the semisimple $H$-module $V$ is
   finite-dimensional, Lemma 7 fails even over $K = \overline{\mathbb{Q}}$ and at $\delta = 1$:
   taking $H = \bigoplus_{n \in \mathbb{N}} K e_n$ (abelian) acting coordinatewise on
   $V = \bigoplus_{n \in \mathbb{N}} K v_n$ (semisimple, with $V^H = 0$), the identity map
   $D(e_n) = v_n$ is a $1$-derivation not of the form $\varphi + \mathrm{ad}_v$.

5. **Counterexample 5 (`lemma_dirsum_infinite_counterexample`, Lemma 1, lines 214–220)**:
   When both the index set and the Lie algebra are infinite-dimensional, Lemma 1 fails over
   $\mathbb{Q}$: for $H = \bigoplus_{n \in \mathbb{N}} \mathbb{Q} e_n$ and $1$-dimensional
   coordinate modules $V_n$, $\mathrm{Der}_1(H, \bigoplus_n V_n)$ is uncountable whereas
   $\bigoplus_n \mathrm{Der}_1(H, V_n)$ is countable.

6. **Counterexample 6 (`lemma_grad_infinite_counterexample`, Lemma 5, lines 356–369)**:
   Without finite generation of the graded Lie algebra $L$, Lemma 5 fails over
   $K = \overline{\mathbb{Q}}$: for $L = \bigoplus_{n \in \mathbb{N}} K e_n$ ($\mathbb{Z}$-graded
   with $e_n$ in degree $n$) acting trivially on itself, $D(e_n) = e_{2n}$ is a $1$-derivation not
   contained in $\bigoplus_{\alpha \in \mathbb{Z}} \mathrm{Der}_1^\alpha(L, L)$.

## Main declarations

* `Papers.arxiv_2211_06645.lemma_u_dim_le_three_counterexample`
* `Papers.arxiv_2211_06645.mainTheorem_derOne_equiv_V_counterexample`
* `Papers.arxiv_2211_06645.mainTheorem_nonvanishing_item_ii_counterexample`
* `Papers.arxiv_2211_06645.lemma_abelian_infinite_counterexample`
* `Papers.arxiv_2211_06645.lemma_dirsum_infinite_counterexample`
* `Papers.arxiv_2211_06645.lemma_grad_infinite_counterexample`
-/

public section

namespace Papers.arxiv_2211_06645

open scoped DirectSum
open LieAlgebra LieModule Module TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isSimple_slFinTwo_ce (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K (SpecialLinear.sl (Fin 2) K) where
  eq_bot_or_eq_top J := by
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      have hne : ∃ x : SpecialLinear.sl (Fin 2) K, x ∈ J ∧ x ≠ 0 := by
        by_contra! hall; exact hJ ((LieSubmodule.eq_bot_iff J).mpr hall)
      obtain ⟨x, hxJ, hx0⟩ := hne
      let f : J →ₗ⁅K⁆ Matrix (Fin 2) (Fin 2) K :=
        (SpecialLinear.sl (Fin 2) K).incl.comp J.incl
      have hIde : f.IsIdealMorphism := by
        rw [LieHom.isIdealMorphism_iff]; intro A y
        obtain ⟨X, r, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq (R := K) (n := Fin 2)
          (fun _ ↦ isUnit_iff_ne_zero.mpr (by norm_num)) A
        refine ⟨⟨⁅X, (y : SpecialLinear.sl (Fin 2) K)⁆, J.lie_mem y.2⟩, ?_⟩
        simp [f, LieRing.of_associative_ring_bracket, add_mul, mul_add]
      have hx_not_center :
          (x : Matrix (Fin 2) (Fin 2) K) ∉ center K (Matrix (Fin 2) (Fin 2) K) := by
        intro hc
        let _ : Invertible (Fintype.card (Fin 2) : K) := invertibleOfNonzero (by norm_num)
        have hder : (x : Matrix (Fin 2) (Fin 2) K) ∈
            (derivedSeries K (Matrix (Fin 2) (Fin 2) K) 1).toSubmodule := by
          rw [TauCeti.derivedSeries_one_eq_slIdeal K (Fin 2), LieSubmodule.mem_toSubmodule,
            TauCeti.mem_slIdeal_iff]
          exact x.2
        exact hx0 (Subtype.ext
          ((TauCeti.isCompl_center_derivedSeries_one_matrix K (Fin 2)).disjoint.le_bot ⟨hc, hder⟩))
      have hsl_le : TauCeti.slIdeal K (Fin 2) ≤ f.idealRange :=
        TauCeti.slIdeal_le_of_notMem_center f.idealRange (by norm_num)
          (f.mem_idealRange ⟨x, hxJ⟩) hx_not_center
      rw [eq_top_iff]; intro y _
      have hy_mem : (y : Matrix (Fin 2) (Fin 2) K) ∈ f.idealRange :=
        hsl_le ((TauCeti.mem_slIdeal_iff (R := K) (n := Fin 2)).mpr y.2)
      rw [← LieIdeal.mem_toLieSubalgebra, hIde.eq] at hy_mem
      obtain ⟨z, hz⟩ := hy_mem
      exact (Subtype.ext hz : (z.1 : SpecialLinear.sl (Fin 2) K) = y) ▸ z.2
  non_abelian h := by
    have ht := TauCeti.isSl2Triple_single (R := K) (n := Fin 2) (i := (0 : Fin 2)) (j := 1)
      (by decide)
    exact ht.h_ne_zero (ht.lie_e_f.symm.trans (h.trivial
      (⟨Matrix.single (0 : Fin 2) 1 (1 : K), by simp⟩ : SpecialLinear.sl (Fin 2) K)
      (⟨Matrix.single (1 : Fin 2) 0 (1 : K), by simp⟩ : SpecialLinear.sl (Fin 2) K)))

private theorem lemma_u_dim_le_three_counterexample_aux
    (K : Type*) [Field K] [CharZero K] :
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let H := TauCeti.slTwoDiagonalCartan K
    let V := TauCeti.Sl2Std K 3
    let δ : K := (-2 : K) / 3
    let D : g →ₗ[K] V := (sl2NegTwoDivNBasis K 3 (by omega) ⟨5, by omega⟩ : g →ₗ[K] V)
    let v : V := TauCeti.Sl2Std.basis K 3 0
    let β : H.root := -TauCeti.slTwoRootIndex K
    LieAlgebra.IsSimple K g ∧
      H.IsCartanSubalgebra ∧
      LieModule.IsTriangularizable K H g ∧
      LieModule.IsIrreducible K g V ∧
      D ≠ 0 ∧
      LieModule.IsDeltaDerivation δ D ∧
      v ≠ 0 ∧
      (∀ α : H.root, α ≠ β → ∀ e' ∈ LieAlgebra.rootSpace H α.1, ⁅e', v⁆ = 0 ∧ D e' = 0) ∧
      Module.finrank K V = 4 ∧
      ¬ Module.finrank K V ≤ 3 := by
  intro g H V δ D v β
  let _ : LieAlgebra.IsSimple K g := isSimple_slFinTwo_ce K
  have hD_eq : D = (slFinTwoBasis K).constr K ![0, Sl2Std.basisVector K 3 0, 0] := by
    simp [D, sl2NegTwoDivNBasis_apply_n_add_two]
  have hDe : D (slFinTwoBasis K 0) = 0 := by
    rw [hD_eq, Basis.constr_basis]; rfl
  have hDf : D (slFinTwoBasis K 1) = v := by
    rw [hD_eq, Basis.constr_basis]
    exact Sl2Std.basisVector_eq_basis (by omega : 0 < 3 + 1)
  have hv_ne : v ≠ 0 := (Sl2Std.basis K 3).ne_zero 0
  have hD_ne : D ≠ 0 := fun h0 ↦ hv_ne (by
    rw [← hDf, h0, LinearMap.zero_apply])
  have hD_delta : LieModule.IsDeltaDerivation δ D := by
    have hmem := (sl2NegTwoDivNBasis K 3 (by omega) ⟨5, by omega⟩).2
    rw [LieModule.mem_deltaDerivationSubmodule_iff] at hmem
    have hδ : (-2 / ((3 : ℕ) : K)) = δ := by norm_num [δ]
    exact Eq.subst (motive := fun x ↦ LieModule.IsDeltaDerivation x D) hδ hmem
  have hev : ⁅slFinTwoBasis K 0, v⁆ = 0 := by
    rw [Sl2Std.lie_slFinTwoBasis_zero, Sl2Std.raise_basis_zero]
  have hroot_span :
      (LieAlgebra.rootSpace H (TauCeti.slTwoRoot K)).toSubmodule = K ∙ slFinTwoBasis K 0 := by
    refine LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span (TauCeti.slTwoRoot K)
      TauCeti.slTwoRoot_isNonZero (slFinTwoBasis K 0) ((slFinTwoBasis K).ne_zero 0) ?_
    rw [slFinTwoBasis_zero]
    exact TauCeti.single_zero_one_mem_rootSpace_slTwoRoot 1
  have hdim : Module.finrank K V = 4 := Sl2Std.finrank_eq (K := K) (n := 3)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hD_ne, hD_delta, hv_ne,
    fun α hαβ e' he' ↦ ?_, hdim, by omega⟩
  have hα_eq : α.1 = TauCeti.slTwoRoot K := by
    rcases TauCeti.eq_slTwoRoot_or_eq_neg_slTwoRoot (H.isNonZero_coe_root α) with h1 | h2
    · exact h1
    · have h2' : (α : LieModule.Weight K H g) = ((-TauCeti.slTwoRootIndex K : H.root) :
          LieModule.Weight K H g) := by
        simpa [TauCeti.coe_slTwoRootIndex] using h2
      exact absurd (Subtype.ext h2' : α = -TauCeti.slTwoRootIndex K) hαβ
  have he'_mem : e' ∈ K ∙ slFinTwoBasis K 0 := by
    rw [← hroot_span, LieSubmodule.mem_toSubmodule, ← hα_eq]
    exact he'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp he'_mem
  refine ⟨?_, ?_⟩
  · rw [smul_lie, hev, smul_zero]
  · rw [map_smul, hDe, smul_zero]

private theorem mainTheorem_derOne_equiv_V_counterexample_aux
    (K : Type*) [Field K] [CharZero K] :
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let V := TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0
    LieAlgebra.IsSemisimple K g ∧
      FiniteDimensional K V ∧
      Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K)) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (1 : K)) = 3 ∧
      Module.finrank K V = 4 ∧
      IsEmpty (LieModule.deltaDerivationSubmodule K g V (1 : K) ≃ₗ[K] V) ∧
      Nonempty
        ((V ⧸ (LieModule.maxTrivSubmodule K g V).toSubmodule) ≃ₗ[K]
          LieModule.deltaDerivationSubmodule K g V (1 : K)) := by
  intro g V
  let _ : LieAlgebra.IsSimple K g := isSimple_slFinTwo_ce K
  have hdim_der :
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (1 : K)) = 3 := by
    have eProd :=
      LieModule.deltaDerivationSubmoduleProdEquiv K g (TauCeti.Sl2Std K 2) (TauCeti.Sl2Std K 0)
        (1 : K)
    rw [eProd.finrank_eq, Module.finrank_prod,
      slFinTwo_derOne_finrank (K := K) 2 (by omega),
      slFinTwo_deltaDerivationSubmodule_zero_eq_bot (K := K) (1 : K),
      finrank_bot]
  have hdim_V : Module.finrank K V = 4 := by
    rw [Module.finrank_prod, Sl2Std.finrank_eq (K := K) (n := 2),
      Sl2Std.finrank_eq (K := K) (n := 0)]
  have hnt : Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K)) :=
    Module.finrank_pos_iff (R := K).mp (by omega)
  have hempty : IsEmpty (LieModule.deltaDerivationSubmodule K g V (1 : K) ≃ₗ[K] V) :=
    ⟨fun e ↦ by
      have h := e.finrank_eq
      omega⟩
  refine ⟨inferInstance, inferInstance, hnt, hdim_der, hdim_V, hempty,
    ⟨LieModule.innerDeltaDerivationEquivQuot K g V⟩⟩

/-- **Counterexample 1 (Lemma 8)**: Over `K = AlgebraicClosure ℚ`, for the
finite-dimensional simple Lie algebra `g = sl (Fin 2) K`, its splitting diagonal Cartan
subalgebra `H = TauCeti.slTwoDiagonalCartan K`, the `4`-dimensional irreducible `g`-module
`V = TauCeti.Sl2Std K 3` (`V(3)`), and `δ = -2 / 3`, the weight-`1` basis `δ`-derivation
`D = sl2NegTwoDivNBasis K 3 (by omega) ⟨5, by omega⟩` (sending `f ↦ v₀` and `e, h ↦ 0`), the
highest-weight vector `v = v₀`, and the negative root `β = -α` satisfy all hypotheses of Lemma 8
(`D ≠ 0`, `LieModule.IsDeltaDerivation δ D`, `v ≠ 0`, and `⁅e', v⁆ = 0 ∧ D e' = 0` for all roots
`α ≠ β` and all `e' ∈ LieAlgebra.rootSpace H α.1`), yet `Module.finrank K V = 4` (so
`¬ Module.finrank K V ≤ 3`). -/
theorem lemma_u_dim_le_three_counterexample :
    let K := AlgebraicClosure ℚ
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let H := TauCeti.slTwoDiagonalCartan K
    let V := TauCeti.Sl2Std K 3
    let δ : K := (-2 : K) / 3
    let D : g →ₗ[K] V := (sl2NegTwoDivNBasis K 3 (by omega) ⟨5, by omega⟩ : g →ₗ[K] V)
    let v : V := TauCeti.Sl2Std.basis K 3 0
    let β : H.root := -TauCeti.slTwoRootIndex K
    LieAlgebra.IsSimple K g ∧
      H.IsCartanSubalgebra ∧
      LieModule.IsTriangularizable K H g ∧
      LieModule.IsIrreducible K g V ∧
      D ≠ 0 ∧
      LieModule.IsDeltaDerivation δ D ∧
      v ≠ 0 ∧
      (∀ α : H.root, α ≠ β → ∀ e' ∈ LieAlgebra.rootSpace H α.1, ⁅e', v⁆ = 0 ∧ D e' = 0) ∧
      Module.finrank K V = 4 ∧
      ¬ Module.finrank K V ≤ 3 :=
  lemma_u_dim_le_three_counterexample_aux (AlgebraicClosure ℚ)

/-- **Counterexample 2 (Main Theorem, item (i))**: Over `K = AlgebraicClosure ℚ`, for the
finite-dimensional semisimple Lie algebra `g = sl (Fin 2) K` and the finite-dimensional reducible
`g`-module `V = TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0` (`V(2) ⊕ V(0)`, which has a `1`-dimensional
invariant subspace `V^g ≃ V(0)`), the space of `1`-derivations `Der_1(g, V)` is nonzero
(`Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K))`) and has `K`-dimension `3`,
whereas `Module.finrank K V = 4`. Consequently `IsEmpty (LieModule.deltaDerivationSubmodule K g V 1
≃ₗ[K] V)`, refuting the literal isomorphism `Der_1(g, V) ≃ V` in Main Theorem item (i) (the
correct general isomorphism being
`Der_1(g, V) ≃ₗ[K] V ⧸ (LieModule.maxTrivSubmodule K g V).toSubmodule`
via `LieModule.innerDeltaDerivationEquivQuot`). -/
theorem mainTheorem_derOne_equiv_V_counterexample :
    let K := AlgebraicClosure ℚ
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let V := TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0
    LieAlgebra.IsSemisimple K g ∧
      FiniteDimensional K V ∧
      Nontrivial (LieModule.deltaDerivationSubmodule K g V (1 : K)) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V (1 : K)) = 3 ∧
      Module.finrank K V = 4 ∧
      IsEmpty (LieModule.deltaDerivationSubmodule K g V (1 : K) ≃ₗ[K] V) ∧
      Nonempty
        ((V ⧸ (LieModule.maxTrivSubmodule K g V).toSubmodule) ≃ₗ[K]
          LieModule.deltaDerivationSubmodule K g V (1 : K)) :=
  mainTheorem_derOne_equiv_V_counterexample_aux (AlgebraicClosure ℚ)

private lemma lie_sl2Std_zero_ce (K : Type*) [Field K] (x : SpecialLinear.sl (Fin 2) K)
    (v : TauCeti.Sl2Std K 0) : ⁅x, v⁆ = 0 := by
  rw [← (slFinTwoBasis K).sum_repr x, sum_lie]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_lie]; fin_cases i
  · simp only [Fin.zero_eta, Sl2Std.lie_slFinTwoBasis_zero]
    have h0 : Sl2Std.raise K 0 v = 0 := funext fun j ↦ by
      rw [Sl2Std.raise_apply, dite_eq_right (by have := j.isLt; omega), Sl2Std.zero_apply]
    rw [h0, smul_zero]
  · simp only [Fin.mk_one, Sl2Std.lie_slFinTwoBasis_one]
    have h0 : Sl2Std.lower K 0 v = 0 := funext fun j ↦ by
      have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
      rw [Sl2Std.lower_apply, dite_eq_right (by omega), Sl2Std.zero_apply]
    rw [h0, smul_zero]
  · simp only [Fin.reduceFinMk, Sl2Std.lie_slFinTwoBasis_two]
    have h0 : Sl2Std.diag K 0 v = 0 := funext fun j ↦ by
      have hj0 : (j : ℕ) = 0 := by have := j.isLt; omega
      rw [Sl2Std.diag_apply, hj0, Nat.cast_zero, mul_zero, sub_self, zero_mul,
        Sl2Std.zero_apply]
    rw [h0, smul_zero]

private theorem mainTheorem_nonvanishing_item_ii_counterexample_aux
    (K : Type*) [Field K] [CharZero K] :
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let V₁ := TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0
    let V₂ := TauCeti.Sl2Std K 1
    let δ : K := (2 : K)⁻¹
    LieAlgebra.IsSimple K g ∧
      LieAlgebra.IsSemisimple K g ∧
      FiniteDimensional K V₁ ∧
      FiniteDimensional K V₂ ∧
      Nontrivial (LieModule.deltaDerivationSubmodule K g V₁ δ) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V₁ δ) = 1 ∧
      (∀ {ι : Type} [DecidableEq ι] (W : ι → LieSubmodule K g V₁),
        DirectSum.IsInternal (fun j ↦ (W j).toSubmodule) →
        (∀ j, LieModule.IsIrreducible K g (W j)) →
        ∃ j, LieModule.IsTrivial g (W j)) ∧
      LieModule.IsIrreducible K g V₂ ∧
      ¬ LieModule.IsTrivial g V₂ ∧
      LieModule.deltaDerivationSubmodule K g V₂ δ = ⊥ := by
  classical
  intro g V₁ V₂ δ
  let _ : LieAlgebra.IsSimple K g := isSimple_slFinTwo_ce K
  have hdim1 : Module.finrank K (LieModule.deltaDerivationSubmodule K g V₁ δ) = 1 := by
    have eProd := LieModule.deltaDerivationSubmoduleProdEquiv K g
      (TauCeti.Sl2Std K 2) (TauCeti.Sl2Std K 0) δ
    have hδ2 : (2 : K) / ((2 : ℕ) + 2) = δ := by norm_num [δ]
    rw [eProd.finrank_eq, Module.finrank_prod, ← hδ2,
      slFinTwo_derTwoDivNAddTwo_finrank (K := K) 2 (by omega),
      slFinTwo_deltaDerivationSubmodule_zero_eq_bot (K := K) (2 / ((2 : ℕ) + 2)),
      finrank_bot, add_zero]
  have hnt1 : Nontrivial (LieModule.deltaDerivationSubmodule K g V₁ δ) :=
    Module.finrank_pos_iff (R := K).mp (by omega)
  have hno_all_nt :
      ∀ {ι : Type} [DecidableEq ι] (W : ι → LieSubmodule K g V₁),
        DirectSum.IsInternal (fun j ↦ (W j).toSubmodule) →
        (∀ j, LieModule.IsIrreducible K g (W j)) →
        ∃ j, LieModule.IsTrivial g (W j) := by
    intro ι _ W hInt hIrr
    by_contra! hnt
    let v₀ : V₁ := (0, Sl2Std.basis K 0 0)
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ (Sl2Std.basis K 0).ne_zero 0 (congrArg Prod.snd h)
    have hv₀_triv : ∀ x : g, ⁅x, v₀⁆ = 0 := fun x ↦
      Prod.ext (lie_zero x) (lie_sl2Std_zero_ce K x _)
    obtain ⟨f, hf⟩ := hInt.2 v₀
    have hf_triv : ∀ (j : ι) (x : g), ⁅x, (f j : V₁)⁆ = 0 := fun j x ↦ by
      let fx : ⨁ i, (W i).toSubmodule :=
        ∑ i ∈ f.support,
          DirectSum.of (fun k ↦ (W k).toSubmodule) i
            ⟨⁅x, (f i : V₁)⁆, (W i).lie_mem (f i).2⟩
      have hcoe : DirectSum.coeAddMonoidHom (fun k ↦ (W k).toSubmodule) fx = 0 := by
        dsimp only [fx]
        rw [map_sum]
        calc
          ∑ i ∈ f.support,
              DirectSum.coeAddMonoidHom (fun k ↦ (W k).toSubmodule)
                (DirectSum.of (fun k ↦ (W k).toSubmodule) i
                  ⟨⁅x, (f i : V₁)⁆, (W i).lie_mem (f i).2⟩)
            = ∑ i ∈ f.support, ⁅x, (f i : V₁)⁆ :=
                Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of _ i _
          _ = ⁅x, ∑ i ∈ f.support, (f i : V₁)⁆ := (lie_sum _ _ _).symm
          _ = ⁅x, DirectSum.coeAddMonoidHom (fun k ↦ (W k).toSubmodule) f⁆ := by
              refine congrArg (⁅x, ·⁆) ?_
              conv_rhs => rw [← DirectSum.sum_support_of f, map_sum]
              exact Finset.sum_congr rfl fun i _ ↦
                (DirectSum.coeAddMonoidHom_of (fun j ↦ (W j).toSubmodule) i (f i)).symm
          _ = ⁅x, v₀⁆ := by rw [hf]
          _ = 0 := hv₀_triv x
      have hfx0 : fx = 0 := hInt.1 (hcoe.trans (map_zero _).symm)
      have hj0 := congrArg (fun d : ⨁ i, (W i).toSubmodule ↦ d j) hfx0
      by_cases hjs : j ∈ f.support
      · have hcomp : fx j = ⟨⁅x, (f j : V₁)⁆, (W j).lie_mem (f j).2⟩ := by
          dsimp only [fx]
          change DirectSum.component ℕ ι (fun k ↦ (W k).toSubmodule) j _ = _
          rw [map_sum, Finset.sum_eq_single j
            (fun i _ hij ↦ DirectSum.of_eq_of_ne i j _ hij.symm)
            (fun h ↦ absurd hjs h)]
          exact DirectSum.of_eq_same j _
        rw [hcomp] at hj0
        exact congrArg Subtype.val hj0
      · rw [DFinsupp.notMem_support_iff.mp hjs]
        exact lie_zero x
    have hf0 : f = 0 := by
      refine DFinsupp.ext fun j ↦ ?_
      have _ := hIrr j
      let wj : W j := ⟨(f j : V₁), (f j).2⟩
      have hmem : wj ∈ LieModule.maxTrivSubmodule K g (W j) :=
        (LieModule.mem_maxTrivSubmodule K g (W j) wj).mpr fun x ↦ Subtype.ext (hf_triv j x)
      have hbot : LieModule.maxTrivSubmodule K g (W j) = ⊥ :=
        (IsSimpleOrder.eq_bot_or_eq_top (LieModule.maxTrivSubmodule K g (W j))).resolve_right
          fun htop ↦ hnt j ⟨fun x w ↦
            (LieModule.mem_maxTrivSubmodule K g (W j) w).mp (htop ▸ LieSubmodule.mem_top w) x⟩
      have hwj0 : wj = 0 := (LieSubmodule.mem_bot _).mp (hbot ▸ hmem)
      exact Subtype.ext (congrArg Subtype.val hwj0)
    exact hv₀_ne (hf ▸ hf0 ▸ map_zero _)
  have htriv2 : ¬ LieModule.IsTrivial g V₂ := by
    intro htriv
    have hbr := htriv.trivial (slFinTwoBasis K 2) (Sl2Std.basis K 1 0)
    rw [Sl2Std.lie_slFinTwoBasis_two, Sl2Std.diag_basis] at hbr
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, sub_zero,
      Nat.cast_one, one_smul] at hbr
    exact (Sl2Std.basis K 1).ne_zero 0 hbr
  have hbot2 : LieModule.deltaDerivationSubmodule K g V₂ δ = ⊥ := by
    by_contra hne
    rcases slFinTwo_deltaDerivationSubmodule_eq_bot_of_ne 1 δ hne with ⟨_, h1 | h2 | ⟨_, hle⟩⟩
    · norm_num [δ] at h1
    · norm_num [δ] at h2
    · omega
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hnt1, hdim1, hno_all_nt,
    inferInstance, htriv2, hbot2⟩

/-- **Counterexample 3 (Main Theorem, item (ii))**: Over `K = AlgebraicClosure ℚ`, for
`g = sl (Fin 2) K` and `δ = 1 / 2`:
1. (*Forward failure*) On `V₁ = TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0` (`V(2) ⊕ V(0)`),
   `Der_{1/2}(g, V₁)` is nonzero (`dim = 1`), yet every direct-sum decomposition of `V₁` into
   irreducible `g`-submodules must contain a trivial summand.
2. (*Reverse failure*) On `V₂ = TauCeti.Sl2Std K 1` (`V(1)`), `V₂` is a single nontrivial
   irreducible module over the unique simple summand `g` and `δ = 1 / 2` is an exceptional
   parameter, yet `Der_{1/2}(g, V₂) = ⊥`. -/
theorem mainTheorem_nonvanishing_item_ii_counterexample :
    let K := AlgebraicClosure ℚ
    let g := LieAlgebra.SpecialLinear.sl (Fin 2) K
    let V₁ := TauCeti.Sl2Std K 2 × TauCeti.Sl2Std K 0
    let V₂ := TauCeti.Sl2Std K 1
    let δ : K := (2 : K)⁻¹
    LieAlgebra.IsSimple K g ∧
      LieAlgebra.IsSemisimple K g ∧
      FiniteDimensional K V₁ ∧
      FiniteDimensional K V₂ ∧
      Nontrivial (LieModule.deltaDerivationSubmodule K g V₁ δ) ∧
      Module.finrank K (LieModule.deltaDerivationSubmodule K g V₁ δ) = 1 ∧
      (∀ {ι : Type} [DecidableEq ι] (W : ι → LieSubmodule K g V₁),
        DirectSum.IsInternal (fun j ↦ (W j).toSubmodule) →
        (∀ j, LieModule.IsIrreducible K g (W j)) →
        ∃ j, LieModule.IsTrivial g (W j)) ∧
      LieModule.IsIrreducible K g V₂ ∧
      ¬ LieModule.IsTrivial g V₂ ∧
      LieModule.deltaDerivationSubmodule K g V₂ δ = ⊥ :=
  mainTheorem_nonvanishing_item_ii_counterexample_aux (AlgebraicClosure ℚ)

/-! ### Infinite-dimensional finiteness obstructions (Lemmas 1, 5, and 7) -/

section InfiniteFinitenessObstructions

open scoped DirectSum

/-- Infinite-dimensional abelian Lie algebra over `K` with underlying vector space `ℕ →₀ K`
and identically zero Lie bracket. -/
@[ext]
structure InfAbelianLie (K : Type*) [Semiring K] where
  /-- Underlying finitely supported function `ℕ →₀ K`. -/
  val : ℕ →₀ K

noncomputable instance (K : Type*) [CommRing K] : AddCommGroup (InfAbelianLie K) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext n; exact add_assoc _ _ _
  zero_add _ := by ext n; exact zero_add _
  add_zero _ := by ext n; exact add_zero _
  nsmul_zero _ := by ext n; exact zero_nsmul _
  nsmul_succ _ _ := by ext n; exact succ_nsmul _ _
  zsmul_zero' _ := by ext n; exact zero_zsmul _
  zsmul_succ' n x := InfAbelianLie.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := InfAbelianLie.ext (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg _ _ := by ext n; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext n; exact neg_add_cancel _
  add_comm _ _ := by ext n; exact add_comm _ _

noncomputable instance (K : Type*) [CommRing K] : Module K (InfAbelianLie K) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := by ext n; exact one_mul _
  mul_smul _ _ _ := by ext n; exact mul_assoc _ _ _
  smul_zero _ := by ext n; exact mul_zero _
  smul_add _ _ _ := by ext n; exact mul_add _ _ _
  add_smul _ _ _ := by ext n; exact add_mul _ _ _
  zero_smul _ := by ext n; exact zero_mul _

noncomputable instance (K : Type*) [CommRing K] : LieRing (InfAbelianLie K) where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

noncomputable instance (K : Type*) [CommRing K] : LieAlgebra K (InfAbelianLie K) where
  lie_smul c _ _ := by
    change (0 : InfAbelianLie K) = c • (0 : InfAbelianLie K)
    rw [smul_zero]

instance (K : Type*) [CommRing K] : IsLieAbelian (InfAbelianLie K) where
  trivial _ _ := rfl

private noncomputable def infBasis (K : Type*) [Field K] (n : ℕ) : InfAbelianLie K :=
  ⟨Finsupp.single n 1⟩

private lemma infAbelianLie_finset_sum_val {K ι : Type*} [CommRing K]
    (s : Finset ι) (f : ι → InfAbelianLie K) (n : ℕ) :
    (∑ i ∈ s, f i).val n = ∑ i ∈ s, (f i).val n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).val n + (∑ i ∈ s, f i).val n = _
    rw [ih]

private lemma infAbelianLie_eq_sum_basis {K : Type*} [Field K] (x : InfAbelianLie K) :
    x = ∑ n ∈ x.val.support, x.val n • infBasis K n := by
  ext m
  rw [infAbelianLie_finset_sum_val]
  by_cases hm : m ∈ x.val.support
  · rw [Finset.sum_eq_single m
      (fun n _ hnm ↦ by
        change x.val n * Finsupp.single n (1 : K) m = 0
        rw [Finsupp.single_eq_of_ne hnm.symm, mul_zero])
      (fun h ↦ absurd hm h)]
    change x.val m = x.val m * Finsupp.single m (1 : K) m
    rw [Finsupp.single_eq_same, mul_one]
  · rw [Finsupp.notMem_support_iff.mp hm, Finset.sum_eq_zero]
    intro n hn
    have hmn : m ≠ n := by rintro rfl; exact hm hn
    change x.val n * Finsupp.single n (1 : K) m = 0
    rw [Finsupp.single_eq_of_ne hmn, mul_zero]

private lemma not_finite_infAbelianLie (K : Type*) [Field K] :
    ¬ Module.Finite K (InfAbelianLie K) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N : ℕ := (s.biUnion fun x ↦ x.val.support).sup id + 1
  have hzero : ∀ y ∈ Submodule.span K (s : Set (InfAbelianLie K)), y.val N = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      by_contra hne
      have hmem : N ∈ s.biUnion fun z ↦ z.val.support :=
        Finset.mem_biUnion.mpr ⟨x, hx, Finsupp.mem_support_iff.mpr hne⟩
      have hle : N ≤ (s.biUnion fun z ↦ z.val.support).sup id :=
        Finset.le_sup (f := id) hmem
      omega
    | zero => rfl
    | add a b _ _ ha hb => change a.val N + b.val N = 0; rw [ha, hb, add_zero]
    | smul c a _ ha => change c * a.val N = 0; rw [ha, mul_zero]
  have h1 : (infBasis K N).val N = 0 := hzero _ (hs ▸ Submodule.mem_top)
  simp [infBasis] at h1

/-- Infinite-dimensional semisimple `InfAbelianLie K`-module with underlying vector space
`ℕ →₀ K` and coordinatewise scalar action `⁅x, v⁆ n = x n * v n`. -/
@[ext]
structure InfPointwiseMod (K : Type*) [Semiring K] where
  /-- Underlying finitely supported function `ℕ →₀ K`. -/
  val : ℕ →₀ K

noncomputable instance (K : Type*) [CommRing K] : AddCommGroup (InfPointwiseMod K) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by ext n; exact add_assoc _ _ _
  zero_add _ := by ext n; exact zero_add _
  add_zero _ := by ext n; exact add_zero _
  nsmul_zero _ := by ext n; exact zero_nsmul _
  nsmul_succ _ _ := by ext n; exact succ_nsmul _ _
  zsmul_zero' _ := by ext n; exact zero_zsmul _
  zsmul_succ' n x := InfPointwiseMod.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := InfPointwiseMod.ext (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg _ _ := by ext n; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext n; exact neg_add_cancel _
  add_comm _ _ := by ext n; exact add_comm _ _

noncomputable instance (K : Type*) [CommRing K] : Module K (InfPointwiseMod K) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := by ext n; exact one_mul _
  mul_smul _ _ _ := by ext n; exact mul_assoc _ _ _
  smul_zero _ := by ext n; exact mul_zero _
  smul_add _ _ _ := by ext n; exact mul_add _ _ _
  add_smul _ _ _ := by ext n; exact add_mul _ _ _
  zero_smul _ := by ext n; exact zero_mul _

noncomputable instance (K : Type*) [CommRing K] :
    LieRingModule (InfAbelianLie K) (InfPointwiseMod K) where
  bracket x v := ⟨Finsupp.zipWith (· * ·) (mul_zero 0) x.val v.val⟩
  add_lie _ _ _ := by ext n; exact add_mul _ _ _
  lie_add _ _ _ := by ext n; exact mul_add _ _ _
  leibniz_lie x y v := by
    ext n
    change x.val n * (y.val n * v.val n) = (0 : K) * v.val n + y.val n * (x.val n * v.val n)
    ring

noncomputable instance (K : Type*) [CommRing K] :
    LieModule K (InfAbelianLie K) (InfPointwiseMod K) where
  smul_lie c x v := by ext n; exact mul_assoc c (x.val n) (v.val n)
  lie_smul c x v := by
    ext n
    change x.val n * (c * v.val n) = c * (x.val n * v.val n)
    ring

private lemma infPointwiseMod_finset_sum_val {K ι : Type*} [CommRing K]
    (s : Finset ι) (f : ι → InfPointwiseMod K) (n : ℕ) :
    (∑ i ∈ s, f i).val n = ∑ i ∈ s, (f i).val n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).val n + (∑ i ∈ s, f i).val n = _
    rw [ih]

private theorem lemma_abelian_infinite_counterexample_aux (K : Type*) [Field K] :
    let H := InfAbelianLie K
    let V := InfPointwiseMod K
    let D : H →ₗ[K] V :=
      { toFun := fun x ↦ ⟨x.val⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    IsLieAbelian H ∧
      ¬ FiniteDimensional K H ∧
      ¬ FiniteDimensional K V ∧
      ComplementedLattice (LieSubmodule K H V) ∧
      LieModule.IsDeltaDerivation (1 : K) D ∧
      ¬ ∃ (φ : H →ₗ[K] LieModule.maxTrivSubmodule K H V) (v : V),
        ∀ x : H, D x = (φ x : V) + ⁅x, v⁆ := by
  intro H V D
  have hnotfinH : ¬ FiniteDimensional K H := not_finite_infAbelianLie K
  have hnotfinV : ¬ FiniteDimensional K V := fun hfinV ↦ hnotfinH (by
    let e : H ≃ₗ[K] V :=
      { toFun := fun x ↦ ⟨x.val⟩
        invFun := fun v ↦ ⟨v.val⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.symm.finiteDimensional)
  have hcomp : ComplementedLattice (LieSubmodule K H V) := by
    refine ⟨fun M ↦ ?_⟩
    let S : Set ℕ := { n | ∃ v ∈ M, v.val n ≠ 0 }
    have he_mem : ∀ n ∈ S, (⟨Finsupp.single n 1⟩ : V) ∈ M := by
      rintro n ⟨v, hvM, hvn⟩
      have hbr : ⁅(⟨Finsupp.single n (v.val n)⁻¹⟩ : H), v⁆ ∈ M := M.lie_mem hvM
      have heq : ⁅(⟨Finsupp.single n (v.val n)⁻¹⟩ : H), v⁆ = ⟨Finsupp.single n 1⟩ := by
        ext m
        change Finsupp.single n (v.val n)⁻¹ m * v.val m = Finsupp.single n 1 m
        by_cases hmn : m = n
        · subst hmn
          rw [Finsupp.single_eq_same, Finsupp.single_eq_same, inv_mul_cancel₀ hvn]
        · rw [Finsupp.single_eq_of_ne hmn, Finsupp.single_eq_of_ne hmn, zero_mul]
      rwa [heq] at hbr
    let N : LieSubmodule K H V :=
      { carrier := { v | ∀ n ∈ S, v.val n = 0 }
        add_mem' := fun {u w} hu hw n hn ↦ by
          change u.val n + w.val n = 0; rw [hu n hn, hw n hn, add_zero]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c {v} hv n hn ↦ by
          change c * v.val n = 0; rw [hv n hn, mul_zero]
        lie_mem := fun {x v} hv n hn ↦ by
          change x.val n * v.val n = 0; rw [hv n hn, mul_zero] }
    refine ⟨N, ?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro v ⟨hvM, hvN⟩
      rw [LieSubmodule.mem_bot]
      ext n
      by_contra hvn
      exact hvn (hvN n ⟨v, hvM, hvn⟩)
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      let _ := Classical.propDecidable
      let vM : V := ∑ n ∈ v.val.support.filter (· ∈ S), v.val n • (⟨Finsupp.single n 1⟩ : V)
      have hvM : vM ∈ M := sum_mem fun n hn ↦
        M.smul_mem _ (he_mem n (Finset.mem_filter.mp hn).2)
      have hvN : v - vM ∈ N := by
        intro n hnS
        change v.val n - vM.val n = 0
        rw [sub_eq_zero, infPointwiseMod_finset_sum_val]
        by_cases hns : n ∈ v.val.support
        · have hnf : n ∈ v.val.support.filter (· ∈ S) := Finset.mem_filter.mpr ⟨hns, hnS⟩
          rw [Finset.sum_eq_single n
            (fun k _ hkn ↦ by
              change v.val k * Finsupp.single k 1 n = 0
              rw [Finsupp.single_eq_of_ne (Ne.symm hkn), mul_zero])
            (fun h ↦ absurd hnf h)]
          change v.val n = v.val n * Finsupp.single n 1 n
          rw [Finsupp.single_eq_same, mul_one]
        · rw [Finsupp.notMem_support_iff.mp hns, Finset.sum_eq_zero]
          intro k hk
          have hkn : n ≠ k := fun h ↦ hns (h ▸ (Finset.mem_filter.mp hk).1)
          change v.val k * Finsupp.single k 1 n = 0
          rw [Finsupp.single_eq_of_ne hkn, mul_zero]
      have hadd : vM + (v - vM) = v := add_sub_cancel vM v
      rw [← hadd]
      exact (M ⊔ N).add_mem ((le_sup_left : M ≤ M ⊔ N) hvM) ((le_sup_right : N ≤ M ⊔ N) hvN)
  have hD : LieModule.IsDeltaDerivation (1 : K) D := fun x y ↦ by
    ext n
    change (0 : K) = (1 : K) * (x.val n * y.val n - y.val n * x.val n)
    ring
  have hnot_decomp : ¬ ∃ (φ : H →ₗ[K] LieModule.maxTrivSubmodule K H V) (v : V),
      ∀ x : H, D x = (φ x : V) + ⁅x, v⁆ := by
    rintro ⟨φ, v, hEq⟩
    let N : ℕ := v.val.support.sup id + 1
    have hvN : v.val N = 0 := by
      by_contra hne
      have hle : N ≤ v.val.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
      omega
    have hφ0 : (φ (infBasis K N) : V).val N = 0 := by
      have hmem := (LieModule.mem_maxTrivSubmodule K H V _).mp (φ (infBasis K N)).2 (infBasis K N)
      have hN := congrArg (fun w : V ↦ w.val N) hmem
      change Finsupp.single N (1 : K) N * (φ (infBasis K N) : V).val N = 0 at hN
      rwa [Finsupp.single_eq_same, one_mul] at hN
    have hN := congrArg (fun w : V ↦ w.val N) (hEq (infBasis K N))
    change Finsupp.single N (1 : K) N =
      (φ (infBasis K N) : V).val N + Finsupp.single N (1 : K) N * v.val N at hN
    rw [Finsupp.single_eq_same, hφ0, hvN, mul_zero, add_zero] at hN
    exact one_ne_zero hN
  exact ⟨inferInstance, hnotfinH, hnotfinV, hcomp, hD, hnot_decomp⟩

/-- **Counterexample 4 (Lemma 7 without finiteness hypotheses)**: Over `K = AlgebraicClosure ℚ`,
the infinite-dimensional abelian Lie algebra `H = InfAbelianLie K` acting coordinatewise on the
infinite-dimensional semisimple `H`-module `V = InfPointwiseMod K` admits a `1`-derivation
`D : H →ₗ[K] V` (`D x = ⟨x.val⟩`) that cannot be decomposed as `φ + ad_v` with `φ : H →ₗ[K] V^H`
and `v : V`. Thus Lemma 7 genuinely requires finite-dimensionality of at least one of `V` or `H`.
-/
theorem lemma_abelian_infinite_counterexample :
    let K := AlgebraicClosure ℚ
    let H := InfAbelianLie K
    let V := InfPointwiseMod K
    let D : H →ₗ[K] V :=
      { toFun := fun x ↦ ⟨x.val⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    IsLieAbelian H ∧
      ¬ FiniteDimensional K H ∧
      ¬ FiniteDimensional K V ∧
      ComplementedLattice (LieSubmodule K H V) ∧
      LieModule.IsDeltaDerivation (1 : K) D ∧
      ¬ ∃ (φ : H →ₗ[K] LieModule.maxTrivSubmodule K H V) (v : V),
        ∀ x : H, D x = (φ x : V) + ⁅x, v⁆ :=
  lemma_abelian_infinite_counterexample_aux (AlgebraicClosure ℚ)

/-- One-dimensional `InfAbelianLie K`-module supported at coordinate `n : ℕ`, with scalar action
`⁅x, c⁆ = x n * c`. -/
@[ext]
structure InfCoordMod (K : Type*) (n : ℕ) where
  /-- Underlying scalar value in `K`. -/
  val : K

instance (K : Type*) [CommRing K] (n : ℕ) : AddCommGroup (InfCoordMod K n) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' k x := InfCoordMod.ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := InfCoordMod.ext (SubNegMonoid.zsmul_neg' k x.val)
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance (K : Type*) [CommRing K] (n : ℕ) : Module K (InfCoordMod K n) where
  smul c x := ⟨c * x.val⟩
  one_smul _ := by ext; exact one_mul _
  mul_smul _ _ _ := by ext; exact mul_assoc _ _ _
  smul_zero _ := by ext; exact mul_zero _
  smul_add _ _ _ := by ext; exact mul_add _ _ _
  add_smul _ _ _ := by ext; exact add_mul _ _ _
  zero_smul _ := by ext; exact zero_mul _

noncomputable instance (K : Type*) [CommRing K] (n : ℕ) :
    LieRingModule (InfAbelianLie K) (InfCoordMod K n) where
  bracket x c := ⟨x.val n * c.val⟩
  add_lie _ _ _ := by ext; exact add_mul _ _ _
  lie_add _ _ _ := by ext; exact mul_add _ _ _
  leibniz_lie x y c := by
    ext
    change x.val n * (y.val n * c.val) = (0 : K) * c.val + y.val n * (x.val n * c.val)
    ring

noncomputable instance (K : Type*) [CommRing K] (n : ℕ) :
    LieModule K (InfAbelianLie K) (InfCoordMod K n) where
  smul_lie c x v := by ext; exact mul_assoc c (x.val n) v.val
  lie_smul c x v := by
    ext
    change x.val n * (c * v.val) = c * (x.val n * v.val)
    ring

private lemma derOne_infCoordMod_apply_basis_ne {K : Type*} [Field K] {n m : ℕ} (hmn : m ≠ n)
    (D : LieModule.deltaDerivationSubmodule K (InfAbelianLie K) (InfCoordMod K n) (1 : K)) :
    D.1 (infBasis K m) = 0 := by
  have h := (LieModule.mem_deltaDerivationSubmodule_iff.mp D.2) (infBasis K n) (infBasis K m)
  rw [show ⁅infBasis K n, infBasis K m⁆ = 0 from rfl, map_zero] at h
  have hval := congrArg InfCoordMod.val h
  change (0 : K) = (1 : K) * (Finsupp.single n (1 : K) n * (D.1 (infBasis K m)).val -
    Finsupp.single m (1 : K) n * (D.1 (infBasis K n)).val) at hval
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hmn.symm, one_mul, zero_mul, sub_zero,
    one_mul] at hval
  exact InfCoordMod.ext hval.symm

private lemma derOne_infCoordMod_eq_of_apply_basis {K : Type*} [Field K] {n : ℕ}
    {D₁ D₂ : LieModule.deltaDerivationSubmodule K (InfAbelianLie K) (InfCoordMod K n) (1 : K)}
    (h : (D₁.1 (infBasis K n)).val = (D₂.1 (infBasis K n)).val) : D₁ = D₂ := by
  refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
  rw [infAbelianLie_eq_sum_basis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul]
  by_cases hmn : m = n
  · subst hmn; rw [InfCoordMod.ext h]
  · rw [derOne_infCoordMod_apply_basis_ne hmn D₁, derOne_infCoordMod_apply_basis_ne hmn D₂]

/-- **Counterexample 5 (Lemma 1 without finiteness hypotheses)**: Over `ℚ`, for the
infinite-dimensional abelian Lie algebra `H = InfAbelianLie ℚ` and the countable family of
`1`-dimensional modules `V n = InfCoordMod ℚ n`, the space `Der_1(H, ⨁ n, V n)` is uncountable
while `⨁ n, Der_1(H, V n)` is countable. Consequently there is no `ℚ`-linear equivalence between
them, showing that Lemma 1 requires either a finite index set or a finitely generated Lie algebra.
-/
theorem lemma_dirsum_infinite_counterexample :
    let H := InfAbelianLie ℚ
    let V := fun n : ℕ ↦ InfCoordMod ℚ n
    ¬ Module.Finite ℚ H ∧
      IsEmpty
        (LieModule.deltaDerivationSubmodule ℚ H (⨁ n : ℕ, V n) (1 : ℚ) ≃ₗ[ℚ]
          ⨁ n : ℕ, LieModule.deltaDerivationSubmodule ℚ H (V n) (1 : ℚ)) := by
  intro H V
  refine ⟨not_finite_infAbelianLie ℚ, ⟨fun e ↦ ?_⟩⟩
  let _ : ∀ n, DecidableEq (LieModule.deltaDerivationSubmodule ℚ H (V n) (1 : ℚ)) :=
    fun _ ↦ Classical.decEq _
  let Φ : (⨁ n : ℕ, LieModule.deltaDerivationSubmodule ℚ H (V n) (1 : ℚ)) → List ℚ :=
    fun f ↦ (List.range (f.support.sup id + 1)).map fun i ↦ ((f i).1 (infBasis ℚ i)).val
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    have hlen : f.support.sup id + 1 = g.support.sup id + 1 := by
      simpa [Φ] using congrArg List.length hfg
    refine DFinsupp.ext fun n ↦ ?_
    by_cases hn : n < f.support.sup id + 1
    · have hfn : ((f n).1 (infBasis ℚ n)).val = ((g n).1 (infBasis ℚ n)).val := by
        have hi := congrArg (fun l : List ℚ ↦ l[n]?) hfg
        have hng : n < g.support.sup id + 1 := hlen ▸ hn
        simp only [Φ, List.getElem?_map, List.getElem?_range, hn, hng,
          Option.map_some, Option.some.injEq] at hi
        exact hi
      exact derOne_infCoordMod_eq_of_apply_basis hfn
    · have hnf : n ∉ f.support := fun hm ↦
        hn (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
      have hng : n ∉ g.support := fun hm ↦ by
        have hlt : n < g.support.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
        omega
      rw [DFinsupp.notMem_support_iff.mp hnf, DFinsupp.notMem_support_iff.mp hng]
  have hcount_rhs : Countable (⨁ n : ℕ, LieModule.deltaDerivationSubmodule ℚ H (V n) (1 : ℚ)) :=
    hΦ_inj.countable
  let Ψ : (ℕ → Bool) → LieModule.deltaDerivationSubmodule ℚ H (⨁ n : ℕ, V n) (1 : ℚ) := fun b ↦
    ⟨{ toFun := fun x ↦ ∑ n ∈ x.val.support,
         DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * x.val n⟩
       map_add' := fun x y ↦ DFinsupp.ext fun m ↦ by
         have hcomp (z : H) :
             (∑ n ∈ z.val.support,
               DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * z.val n⟩) m =
               ⟨(if b m then (1 : ℚ) else 0) * z.val m⟩ := by
           change DirectSum.component ℚ ℕ V m _ = _
           rw [map_sum]
           by_cases hm : m ∈ z.val.support
           · rw [Finset.sum_eq_single m
               (fun n _ hnm ↦ DirectSum.of_eq_of_ne n m _ hnm.symm)
               (fun h ↦ absurd hm h), ← DirectSum.apply_eq_component, DirectSum.of_eq_same]
           · rw [Finset.sum_eq_zero fun n hn ↦
               DirectSum.of_eq_of_ne n m _ (fun h ↦ hm (h ▸ hn))]
             rw [Finsupp.notMem_support_iff.mp hm, mul_zero]; rfl
         rw [DFinsupp.add_apply, hcomp (x + y), hcomp x, hcomp y]
         ext; change _ * (x.val m + y.val m) = _ + _; ring
       map_smul' := fun r x ↦ DFinsupp.ext fun m ↦ by
         have hcomp (z : H) :
             (∑ n ∈ z.val.support,
               DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * z.val n⟩) m =
               ⟨(if b m then (1 : ℚ) else 0) * z.val m⟩ := by
           change DirectSum.component ℚ ℕ V m _ = _
           rw [map_sum]
           by_cases hm : m ∈ z.val.support
           · rw [Finset.sum_eq_single m
               (fun n _ hnm ↦ DirectSum.of_eq_of_ne n m _ hnm.symm)
               (fun h ↦ absurd hm h), ← DirectSum.apply_eq_component, DirectSum.of_eq_same]
           · rw [Finset.sum_eq_zero fun n hn ↦
               DirectSum.of_eq_of_ne n m _ (fun h ↦ hm (h ▸ hn))]
             rw [Finsupp.notMem_support_iff.mp hm, mul_zero]; rfl
         rw [RingHom.id_apply, hcomp (r • x)]
         change _ = r • (∑ n ∈ x.val.support,
           DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * x.val n⟩) m
         rw [hcomp x]
         ext; change _ * (r * x.val m) = r * (_ * x.val m); ring },
     LieModule.mem_deltaDerivationSubmodule_iff.mpr fun x y ↦ DFinsupp.ext fun m ↦ by
       have hcomp (z : H) :
           (∑ n ∈ z.val.support,
             DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * z.val n⟩) m =
             ⟨(if b m then (1 : ℚ) else 0) * z.val m⟩ := by
         change DirectSum.component ℚ ℕ V m _ = _
         rw [map_sum]
         by_cases hm : m ∈ z.val.support
         · rw [Finset.sum_eq_single m
             (fun n _ hnm ↦ DirectSum.of_eq_of_ne n m _ hnm.symm)
             (fun h ↦ absurd hm h), ← DirectSum.apply_eq_component, DirectSum.of_eq_same]
         · rw [Finset.sum_eq_zero fun n hn ↦
             DirectSum.of_eq_of_ne n m _ (fun h ↦ hm (h ▸ hn))]
           rw [Finsupp.notMem_support_iff.mp hm, mul_zero]; rfl
       have h0 : (0 : H).val.support = ∅ := Finsupp.support_zero
       change (∑ n ∈ (0 : H).val.support,
         DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * (0 : H).val n⟩) m =
         ((1 : ℚ) • (⁅x, ∑ n ∈ y.val.support,
           DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * y.val n⟩⁆ -
           ⁅y, ∑ n ∈ x.val.support,
             DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * x.val n⟩⁆)) m
       rw [h0, Finset.sum_empty]
       change (0 : V m) = (1 : ℚ) • (⁅x, (∑ n ∈ y.val.support,
         DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * y.val n⟩) m⁆ -
         ⁅y, (∑ n ∈ x.val.support,
           DirectSum.of V n ⟨(if b n then (1 : ℚ) else 0) * x.val n⟩) m⁆)
       rw [hcomp y, hcomp x]
       ext
       change (0 : ℚ) = (1 : ℚ) * (x.val m * ((if b m then (1 : ℚ) else 0) * y.val m) -
         y.val m * ((if b m then (1 : ℚ) else 0) * x.val m))
       ring⟩
  have hΨ_inj : Function.Injective Ψ := by
    intro b₁ b₂ hEq
    funext n
    have hn := congrArg (fun D : LieModule.deltaDerivationSubmodule ℚ H (⨁ k : ℕ, V k) (1 : ℚ) ↦
      (D.1 (infBasis ℚ n) n).val) hEq
    have hsupp : (infBasis ℚ n).val.support = {n} :=
      Finsupp.support_single n one_ne_zero
    have heval (b : ℕ → Bool) :
        ((Ψ b).1 (infBasis ℚ n) n).val = if b n then (1 : ℚ) else 0 := by
      change ((∑ k ∈ (infBasis ℚ n).val.support,
        DirectSum.of V k ⟨(if b k then (1 : ℚ) else 0) * (infBasis ℚ n).val k⟩) n).val = _
      rw [hsupp, Finset.sum_singleton, DirectSum.of_eq_same]
      change (if b n then (1 : ℚ) else 0) * Finsupp.single n (1 : ℚ) n = _
      rw [Finsupp.single_eq_same, mul_one]
    rw [heval b₁, heval b₂] at hn
    cases hb1 : b₁ n <;> cases hb2 : b₂ n <;> simp_all
  have hcount_bool : Countable (ℕ → Bool) := (e.injective.comp hΨ_inj).countable
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hs (fun n ↦ !(s n n))
  have hkk := congrFun hk k
  cases h : s k k <;> simp_all

/-- Canonical `ℤ`-grading of `InfAbelianLie K` placing the `n`-th basis vector in degree `n : ℤ`
(and `⊥` in negative degrees). -/
@[expose] def infAbelianGrading (K : Type*) [Field K] (α : ℤ) :
    Submodule K (InfAbelianLie K) where
  carrier := { x | ∀ n : ℕ, (n : ℤ) ≠ α → x.val n = 0 }
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy n hn := by
    change x.val n + y.val n = 0; rw [hx n hn, hy n hn, add_zero]
  smul_mem' c {x} hx n hn := by
    change c * x.val n = 0; rw [hx n hn, mul_zero]

noncomputable instance (K : Type*) [Field K] :
    DirectSum.Decomposition (infAbelianGrading K) where
  decompose' x :=
    ∑ n ∈ x.val.support,
      DirectSum.of (fun α : ℤ ↦ infAbelianGrading K α) (n : ℤ)
        ⟨⟨Finsupp.single n (x.val n)⟩, fun m hm ↦
          Finsupp.single_eq_of_ne (fun h ↦ hm (by omega))⟩
  left_inv x := by
    rw [map_sum]
    ext m
    rw [infAbelianLie_finset_sum_val]
    by_cases hm : m ∈ x.val.support
    · rw [Finset.sum_eq_single m
        (fun n _ hnm ↦ by
          rw [DirectSum.coeAddMonoidHom_of]
          change Finsupp.single n (x.val n) m = 0
          exact Finsupp.single_eq_of_ne hnm.symm)
        (fun h ↦ absurd hm h), DirectSum.coeAddMonoidHom_of]
      change Finsupp.single m (x.val m) m = x.val m
      exact Finsupp.single_eq_same
    · rw [Finsupp.notMem_support_iff.mp hm, Finset.sum_eq_zero]
      intro n hn
      have hmn : m ≠ n := by rintro rfl; exact hm hn
      rw [DirectSum.coeAddMonoidHom_of]
      change Finsupp.single n (x.val n) m = 0
      exact Finsupp.single_eq_of_ne hmn
  right_inv f := by
    have hcomp (x : InfAbelianLie K) (β : ℤ) (m : ℕ) :
        (((∑ n ∈ x.val.support,
          DirectSum.of (fun α : ℤ ↦ infAbelianGrading K α) (n : ℤ)
            ⟨⟨Finsupp.single n (x.val n)⟩, fun k hk ↦
              Finsupp.single_eq_of_ne (fun h ↦ hk (by omega))⟩) β :
          infAbelianGrading K β) : InfAbelianLie K).val m =
          if (m : ℤ) = β then x.val m else 0 := by
      have h1 :
          (∑ n ∈ x.val.support,
            DirectSum.of (fun α : ℤ ↦ infAbelianGrading K α) (n : ℤ)
              ⟨⟨Finsupp.single n (x.val n)⟩, fun k hk ↦
                Finsupp.single_eq_of_ne (fun h ↦ hk (by omega))⟩) β =
            DirectSum.component K ℤ (fun α : ℤ ↦ infAbelianGrading K α) β
              (∑ n ∈ x.val.support,
                DirectSum.of (fun α : ℤ ↦ infAbelianGrading K α) (n : ℤ)
                  ⟨⟨Finsupp.single n (x.val n)⟩, fun k hk ↦
                    Finsupp.single_eq_of_ne (fun h ↦ hk (by omega))⟩) := rfl
      rw [h1, map_sum]
      by_cases hβ : (m : ℤ) = β
      · simp only [hβ, ↓reduceIte]
        by_cases hm : m ∈ x.val.support
        · rw [Finset.sum_eq_single m
            (fun n _ hnm ↦ DirectSum.of_eq_of_ne (n : ℤ) β _ (by omega))
            (fun h ↦ absurd hm h), ← DirectSum.apply_eq_component]
          subst hβ
          rw [DirectSum.of_eq_same]
          exact Finsupp.single_eq_same
        · rw [Finsupp.notMem_support_iff.mp hm, Finset.sum_eq_zero]
          · rfl
          · intro n hn
            have hnm : n ≠ m := fun h ↦ hm (h ▸ hn)
            exact DirectSum.of_eq_of_ne (n : ℤ) β _ (by omega)
      · simp only [hβ, ↓reduceIte]
        by_cases hex : ∃ n ∈ x.val.support, (n : ℤ) = β
        · obtain ⟨n, hn, hnβ⟩ := hex
          rw [Finset.sum_eq_single n
            (fun k _ hkn ↦ DirectSum.of_eq_of_ne (k : ℤ) β _ (by omega))
            (fun h ↦ absurd hn h), ← DirectSum.apply_eq_component]
          subst hnβ
          rw [DirectSum.of_eq_same]
          exact Finsupp.single_eq_of_ne (by omega)
        · push Not at hex
          rw [Finset.sum_eq_zero fun (n : ℕ) hn ↦
            DirectSum.of_eq_of_ne (n : ℤ) β _ (hex n hn).symm]
          rfl
    have hadd (x y : InfAbelianLie K) :
        (∑ n ∈ (x + y).val.support,
          DirectSum.of (fun α : ℤ ↦ infAbelianGrading K α) (n : ℤ)
            ⟨⟨Finsupp.single n ((x + y).val n)⟩, fun k hk ↦
              Finsupp.single_eq_of_ne (fun h ↦ hk (by omega))⟩) =
        (∑ n ∈ x.val.support,
          DirectSum.of (fun α : ℤ ↦ infAbelianGrading K α) (n : ℤ)
            ⟨⟨Finsupp.single n (x.val n)⟩, fun k hk ↦
              Finsupp.single_eq_of_ne (fun h ↦ hk (by omega))⟩) +
        (∑ n ∈ y.val.support,
          DirectSum.of (fun α : ℤ ↦ infAbelianGrading K α) (n : ℤ)
            ⟨⟨Finsupp.single n (y.val n)⟩, fun k hk ↦
              Finsupp.single_eq_of_ne (fun h ↦ hk (by omega))⟩) := by
      refine DFinsupp.ext fun β ↦ Subtype.ext (InfAbelianLie.ext (Finsupp.ext fun m ↦ ?_))
      rw [DFinsupp.add_apply]
      change _ = ((_ : infAbelianGrading K β) : InfAbelianLie K).val m +
        ((_ : infAbelianGrading K β) : InfAbelianLie K).val m
      rw [hcomp (x + y) β m, hcomp x β m, hcomp y β m]
      split_ifs
      · rfl
      · exact (add_zero 0).symm
    induction f using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      have h0 : (0 : InfAbelianLie K).val.support = ∅ := Finsupp.support_zero
      rw [h0, Finset.sum_empty]
    | of α x =>
      rw [DirectSum.coeAddMonoidHom_of]
      refine DFinsupp.ext fun β ↦ Subtype.ext (InfAbelianLie.ext (Finsupp.ext fun m ↦ ?_))
      rw [hcomp x.1 β m]
      by_cases hβα : β = α
      · subst hβα
        rw [DirectSum.of_eq_same]
        by_cases hm : (m : ℤ) = β
        · simp [hm]
        · simp [hm, x.2 m hm]
      · rw [DirectSum.of_eq_of_ne α β _ hβα]
        change (if (m : ℤ) = β then x.1.val m else 0) = 0
        split_ifs with hm
        · exact x.2 m (by omega)
        · rfl
    | add f g hf hg =>
      dsimp only at hf hg ⊢
      rw [map_add, hadd, hf, hg]

noncomputable instance (K : Type*) [Field K] :
    GradedLieAlgebra (infAbelianGrading K) where
  bracket_mem := by intros; exact zero_mem _

noncomputable instance (K : Type*) [Field K] :
    GradedLieModule (infAbelianGrading K) (infAbelianGrading K) where
  bracket_mem := by intros; exact zero_mem _

private theorem lemma_grad_infinite_counterexample_aux (K : Type*) [Field K] :
    let L := InfAbelianLie K
    let ℒ := infAbelianGrading K
    let D : L →ₗ[K] L :=
      { toFun := fun x ↦ ⟨Finsupp.mapDomain (fun n ↦ 2 * n) x.val⟩
        map_add' := fun _ _ ↦ InfAbelianLie.ext Finsupp.mapDomain_add
        map_smul' := fun c x ↦ InfAbelianLie.ext (Finsupp.mapDomain_smul c x.val) }
    ¬ Module.Finite K L ∧
      LieModule.IsDeltaDerivation (1 : K) D ∧
      ¬ DirectSum.IsInternal fun α : ℤ ↦ derDeltaGradedWeightSubmodule ℒ ℒ (1 : K) α := by
  classical
  intro L ℒ D
  have hD : LieModule.IsDeltaDerivation (1 : K) D := fun x y ↦ by
    change D 0 = (1 : K) • ((0 : L) - 0)
    simp
  refine ⟨not_finite_infAbelianLie K, hD, fun hInt ↦ ?_⟩
  obtain ⟨f, hf⟩ := hInt.2 ⟨D, LieModule.mem_deltaDerivationSubmodule_iff.mpr hD⟩
  let N : ℕ := (f.support.image Int.natAbs).sup id + 1
  have hN_not_mem : -(N : ℤ) ∉ f.support := by
    intro hm
    have hmem : N ∈ f.support.image Int.natAbs :=
      Finset.mem_image.mpr ⟨-(N : ℤ), hm, by simp⟩
    have hle : N ≤ (f.support.image Int.natAbs).sup id := Finset.le_sup (f := id) hmem
    omega
  have hcoef :
      (DirectSum.coeAddMonoidHom (fun α : ℤ ↦ derDeltaGradedWeightSubmodule ℒ ℒ (1 : K) α) f).1
        (infBasis K N) =
      ∑ α ∈ f.support, (f α).1.1 (infBasis K N) := by
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
    simp only [Submodule.coe_sum, LinearMap.sum_apply]
  have hval := congrArg (fun w : L ↦ w.val (2 * N))
    ((congrArg (fun d : LieModule.deltaDerivationSubmodule K L L (1 : K) ↦ d.1 (infBasis K N))
      hf).symm.trans hcoef)
  rw [infAbelianLie_finset_sum_val] at hval
  have hlhs : (D (infBasis K N)).val (2 * N) = 1 := by
    change Finsupp.mapDomain (fun n ↦ 2 * n) (Finsupp.single N (1 : K)) (2 * N) = 1
    rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
  have hrhs : ∑ α ∈ f.support, ((f α).1.1 (infBasis K N)).val (2 * N) = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hmem_deg : infBasis K N ∈ ℒ (N : ℤ) := fun m hm ↦
      Finsupp.single_eq_of_ne (by omega)
    have hmap :=
      (LieModule.mem_homogeneousDeltaDerivationSubmodule_neg_iff ℒ ℒ).mp (f α).2
        (N : ℤ) (infBasis K N) hmem_deg
    have hne_deg : ((2 * N : ℕ) : ℤ) ≠ (N : ℤ) - α := by
      intro heq
      have hαeq : α = -(N : ℤ) := by omega
      exact hN_not_mem (hαeq ▸ hα)
    exact hmap (2 * N) hne_deg
  rw [hlhs, hrhs] at hval
  exact one_ne_zero hval

/-- **Counterexample 6 (Lemma 5 without finite generation)**: Over `K = AlgebraicClosure ℚ`,
the `ℤ`-graded infinite-dimensional abelian Lie algebra `L = InfAbelianLie K` (with `e_n` in degree
`n : ℤ`) acting trivially on itself admits the `1`-derivation `D(e_n) = e_{2n}` whose homogeneous
weight components are supported at every `-n` (`n : ℕ`), so `Der_1(L, L)` is not the internal
direct sum of its weight subspaces `derDeltaGradedWeightSubmodule`. Thus Lemma 5 genuinely requires
finite generation of `L`. -/
theorem lemma_grad_infinite_counterexample :
    let K := AlgebraicClosure ℚ
    let L := InfAbelianLie K
    let ℒ := infAbelianGrading K
    let D : L →ₗ[K] L :=
      { toFun := fun x ↦ ⟨Finsupp.mapDomain (fun n ↦ 2 * n) x.val⟩
        map_add' := fun _ _ ↦ InfAbelianLie.ext Finsupp.mapDomain_add
        map_smul' := fun c x ↦ InfAbelianLie.ext (Finsupp.mapDomain_smul c x.val) }
    ¬ Module.Finite K L ∧
      LieModule.IsDeltaDerivation (1 : K) D ∧
      ¬ DirectSum.IsInternal fun α : ℤ ↦ derDeltaGradedWeightSubmodule ℒ ℒ (1 : K) α :=
  lemma_grad_infinite_counterexample_aux (AlgebraicClosure ℚ)

end InfiniteFinitenessObstructions

end Papers.arxiv_2211_06645
