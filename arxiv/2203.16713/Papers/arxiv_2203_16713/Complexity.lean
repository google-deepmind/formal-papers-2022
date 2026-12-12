/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lokshtanov, Bernardo Subercaseaux,
   "Wordle is NP-hard", arXiv:2203.16713 (v2), https://arxiv.org/abs/2203.16713. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16713.DominatingSet
public import Papers.arxiv_2203_16713.Reduction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity-Theoretic Reductions and Hardness Results (Theorems 1–2 & Corollary)

Formalizes the complexity-theoretic statements of Lokshtanov–Subercaseaux,
*Wordle is NP-hard* (`arXiv:2203.16713v2`):
- Self-contained polynomial-size / FPT many-one reduction framework (`PolyBounded`,
  `ManyOneReduction`, `FPTReduction`).
- `lemma_1_fpt_reduction` & `thm_1_reduction`: polynomial-size, parameter-preserving
  (`c ↦ c + 1`) reductions for Lemma 1 (`lem:1`) and Theorem 1 (`thm:1`), plus
  `thm_1_np_and_w2_hard`.
- `fiveCopyGraph` & `thm_2_exact_domNum`: 5-copy disjoint union amplification giving
  `wordleNum (dictG (fiveCopyNb nb)) / 5 = domNum G`, eliminating the `+4` additive
  gap for `thm_2_np_hard` (`k = 5`).
- `cor_inapprox_390`: `(1 + 1/390)`-approximation gap transfer from `domNum` to
  `wordleNum` via `thm_2_sandwich`.
-/

namespace Papers.arxiv_2203_16713

public section

open Finset

/-! ### Polynomial and FPT reduction framework -/

/-- A bounding function `f : ℕ → ℕ` is polynomially bounded if `f n ≤ C * (n + 1)^d`. -/
def PolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, f n ≤ C * (n + 1) ^ d

theorem polyBounded_linear (a b : ℕ) : PolyBounded (fun n ↦ a * n + b) :=
  ⟨a + b, 1, fun n ↦ by
    simp only [pow_one]
    nlinarith⟩

/-- A polynomial-size many-one reduction from `(L₁, size₁)` to `(L₂, size₂)`. -/
def ManyOneReduction {α β : Type*} (L₁ : α → Prop) (L₂ : β → Prop)
    (size₁ : α → ℕ) (size₂ : β → ℕ) (red : α → β) : Prop :=
  (∀ x, L₁ x ↔ L₂ (red x)) ∧ ∃ p : ℕ → ℕ, PolyBounded p ∧ ∀ x, size₂ (red x) ≤ p (size₁ x)

/-- An FPT reduction: a `ManyOneReduction` whose target parameter is bounded by a
function `g` of the source parameter. -/
def FPTReduction {α β : Type*} (L₁ : α → Prop) (L₂ : β → Prop)
    (param₁ : α → ℕ) (param₂ : β → ℕ)
    (size₁ : α → ℕ) (size₂ : β → ℕ) (red : α → β) : Prop :=
  ManyOneReduction L₁ L₂ size₁ size₂ red ∧ ∃ g : ℕ → ℕ, ∀ x, param₂ (red x) ≤ g (param₁ x)

theorem manyOneReduction_comp {α β γ : Type*}
    {L₁ : α → Prop} {L₂ : β → Prop} {L₃ : γ → Prop}
    {s₁ : α → ℕ} {s₂ : β → ℕ} {s₃ : γ → ℕ} {f : α → β} {g : β → γ}
    (hf : ManyOneReduction L₁ L₂ s₁ s₂ f) (hg : ManyOneReduction L₂ L₃ s₂ s₃ g)
    (hpoly : ∀ p q : ℕ → ℕ, PolyBounded p → PolyBounded q →
      ∃ r : ℕ → ℕ, PolyBounded r ∧ ∀ n, q (p n) ≤ r n)
    (hq_mono : ∃ q : ℕ → ℕ, PolyBounded q ∧ Monotone q ∧ ∀ y, s₃ (g y) ≤ q (s₂ y)) :
    ManyOneReduction L₁ L₃ s₁ s₃ (g ∘ f) := by
  obtain ⟨hf_iff, p, hp_poly, hp_sz⟩ := hf
  obtain ⟨hg_iff, _⟩ := hg
  obtain ⟨q, hq_poly, hq_mono, hq_sz⟩ := hq_mono
  obtain ⟨r, hr_poly, hr_le⟩ := hpoly p q hp_poly hq_poly
  refine ⟨fun x ↦ (hf_iff x).trans (hg_iff (f x)), r, hr_poly, fun x ↦ ?_⟩
  exact (hq_sz (f x)).trans ((hq_mono (hp_sz x)).trans (hr_le (s₁ x)))

/-! ### Lemma 1 and Theorem 1 reductions (`lem:1`, `thm:1`) -/

/-- Input instance of `SetCover` / `AlmostSetCover` over `Fin n` with parameter `c ≥ 1`. -/
structure SetCoverInst where
  /-- Universe size `n`. -/
  n : ℕ
  /-- Family of subsets of `Fin n`. -/
  F : Finset (Finset (Fin n))
  /-- Budget parameter `c`. -/
  c : ℕ
  /-- Non-degeneracy `1 ≤ c`. -/
  hc : 1 ≤ c

/-- Input instance of `Wordle`. -/
structure WordleInst where
  /-- Word length `k`. -/
  k : ℕ
  /-- Alphabet type `α`. -/
  α : Type
  /-- Decidable equality on `α`. -/
  [decEq : DecidableEq α]
  /-- Dictionary `D` of words of length `k`. -/
  D : Finset (Fin k → α)
  /-- Allowed number of guesses `ℓ`. -/
  ℓ : ℕ

/-- Decision language for `SetCover`. -/
def SetCoverLang (x : SetCoverInst) : Prop := SetCover x.F x.c
/-- Decision language for `AlmostSetCover`. -/
def AlmostSetCoverLang (x : SetCoverInst) : Prop := AlmostSetCover x.F x.c
/-- Decision language for `Wordle`. -/
def WordleLang (x : WordleInst) : Prop := @IsWordleYes x.α x.decEq x.k x.D x.ℓ

/-- Instance size measure for `SetCoverInst`. -/
def setCoverSize (x : SetCoverInst) : ℕ := x.n + #x.F
/-- Instance size measure for `WordleInst`. -/
def wordleSize (x : WordleInst) : ℕ := x.k + #x.D

/-- Computable map for Lemma 1 (`lem:1`): `(n, F, c) ↦ (2n, doubleFamilyFin F, c)`. -/
def redLemma1 (x : SetCoverInst) : SetCoverInst :=
  ⟨2 * x.n, doubleFamilyFin x.F, x.c, x.hc⟩

/-- **Lemma 1 (`lem:1`) as an FPT reduction** preserving `c` and with linear size blowup `≤ 2`. -/
theorem lemma_1_fpt_reduction :
    FPTReduction SetCoverLang AlmostSetCoverLang
      (fun x ↦ x.c) (fun x ↦ x.c) setCoverSize setCoverSize redLemma1 := by
  refine ⟨⟨fun x ↦ ?_, fun n ↦ 2 * n, polyBounded_linear 2 0, fun x ↦ ?_⟩, id, fun _ ↦ le_rfl⟩
  · dsimp only [SetCoverLang, AlmostSetCoverLang, redLemma1]
    rw [lemma_1 x.F x.c, ← almostSetCover_map_equiv (doubleFinEquiv x.n) (doubleFamily x.F) x.c,
      ← doubleFamilyFin_eq]
  · dsimp only [setCoverSize, redLemma1]
    have hcard := doubleFamilyFin_card_le x.F
    omega

/-- Computable map for Theorem 1 (`thm:1`): `(n, F, c) ↦ (dictF' (doubleFamilyFin F), c + 1)`. -/
def redThm1 (x : SetCoverInst) : WordleInst :=
  ⟨2 * x.n + 1, Sym (2 * x.n), dictF' (doubleFamilyFin x.F), x.c + 1⟩

/-- **Theorem 1 (`thm:1`) as an FPT & polynomial-size reduction** from `SetCover` to `Wordle`:
parameter `c` maps to `c + 1`, word length is `2n + 1`, and dictionary size is `≤ 2n + #F`. -/
theorem thm_1_fpt_reduction :
    FPTReduction SetCoverLang WordleLang
      (fun x ↦ x.c) (fun y ↦ y.ℓ) setCoverSize wordleSize redThm1 := by
  refine ⟨⟨fun x ↦ ?_, fun m ↦ 4 * m + 1, polyBounded_linear 4 1, fun x ↦ ?_⟩,
    fun c ↦ c + 1, fun _ ↦ le_rfl⟩
  · exact setCover_iff_wordle_repaired x.F x.hc
  · dsimp only [wordleSize, setCoverSize, redThm1]
    have hcard := dictF'_doubleFamilyFin_card_le x.F
    omega

/-- **Theorem 1 (`thm:1`) hardness transfer:** any reduction-closed hardness property
(such as `NP`-hardness or `W[2]`-hardness) satisfied by `SetCover` transfers to `Wordle`
via `thm_1_fpt_reduction`. -/
theorem thm_1_hardness_transfer
    (Hard₀ : (SetCoverInst → Prop) → (SetCoverInst → ℕ) → Prop)
    (Hard₁ : (WordleInst → Prop) → (WordleInst → ℕ) → Prop)
    (hclosed : ManyOneReduction SetCoverLang WordleLang setCoverSize wordleSize redThm1 →
      Hard₀ SetCoverLang setCoverSize → Hard₁ WordleLang wordleSize)
    (hSetCover : Hard₀ SetCoverLang setCoverSize) :
    Hard₁ WordleLang wordleSize :=
  hclosed thm_1_fpt_reduction.left hSetCover

/-! ### Theorem 2 (`thm:2`): 5-copy amplification and `k = 5` NP-hardness -/

/-- Disjoint union of 5 copies of `G` on `Fin 5 × V`. -/
def fiveCopyGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin 5 × V) where
  Adj x y := x.fst = y.fst ∧ G.Adj x.snd y.snd
  symm := ⟨fun _ _ h ↦ ⟨h.left.symm, G.symm.symm _ _ h.right⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.snd h.right⟩

/-- Neighbor enumeration for `fiveCopyGraph G` inherited from `nb`. -/
def fiveCopyNb {V : Type*} (nb : V → Fin 4 → V) : (Fin 5 × V) → Fin 4 → Fin 5 × V :=
  fun x j ↦ (x.fst, nb x.snd j)

theorem isNbEnum_fiveCopy {V : Type*} {G : SimpleGraph V} {nb : V → Fin 4 → V}
    (hnb : IsNbEnum G nb) : IsNbEnum (fiveCopyGraph G) (fiveCopyNb nb) := by
  rw [isNbEnum_iff]
  intro ⟨i, v⟩
  refine ⟨fun a b hab ↦ ?_, fun ⟨j, u⟩ ↦ ?_⟩
  · exact (hnb.inj v) (congrArg Prod.snd hab)
  · simp only [fiveCopyGraph, fiveCopyNb]
    constructor
    · rintro ⟨rfl, huv⟩
      obtain ⟨a, ha⟩ := (hnb.adj_iff v u).mp huv
      exact ⟨a, by ext <;> simp [ha]⟩
    · rintro ⟨a, ha⟩
      have hi : i = j := congrArg Prod.fst ha
      have hu : nb v a = u := congrArg Prod.snd ha
      exact ⟨hi, (hnb.adj_iff v u).mpr ⟨a, hu⟩⟩

/-- Domination number of `fiveCopyGraph G` is exactly `5 * domNum G`. -/
theorem domNum_fiveCopy {V : Type*} [Finite V] (G : SimpleGraph V) :
    domNum (fiveCopyGraph G) = 5 * domNum G := by
  classical
  have := Fintype.ofFinite V
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_domNum G
    let S₅ : Finset (Fin 5 × V) := Finset.univ ×ˢ S
    have hS₅ : (fiveCopyGraph G).IsDominatingSet (S₅ : Set (Fin 5 × V)) := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro ⟨i, v⟩
      rcases SimpleGraph.isDominatingSet_iff.mp hS v with hv | ⟨u, huS, huv⟩
      · exact Or.inl (mem_coe.mpr (mem_product.mpr ⟨mem_univ i, mem_coe.mp hv⟩))
      · exact Or.inr ⟨(i, u), mem_coe.mpr (mem_product.mpr ⟨mem_univ i, mem_coe.mp huS⟩),
          rfl, huv⟩
    have hle := domNum_le_of_isDominatingSet hS₅
    have hS₅_card : #S₅ = 5 * #S := by simp [S₅, card_product]
    omega
  · obtain ⟨T, hT, hTcard⟩ := exists_isDominatingSet_domNum (fiveCopyGraph G)
    have hslice : ∀ i : Fin 5,
        domNum G ≤ #(T.filter (fun x ↦ x.fst = i)) := fun i ↦ by
      let Ti : Finset V := (T.filter (fun x ↦ x.fst = i)).image Prod.snd
      have hTi : G.IsDominatingSet (Ti : Set V) := by
        rw [SimpleGraph.isDominatingSet_iff]
        intro v
        rcases SimpleGraph.isDominatingSet_iff.mp hT (i, v) with hv | ⟨⟨j, u⟩, huT, hj, huv⟩
        · exact Or.inl (mem_coe.mpr (mem_image.mpr
            ⟨(i, v), mem_filter.mpr ⟨mem_coe.mp hv, rfl⟩, rfl⟩))
        · dsimp only at hj
          subst hj
          exact Or.inr ⟨u, mem_coe.mpr (mem_image.mpr
            ⟨(i, u), mem_filter.mpr ⟨mem_coe.mp huT, rfl⟩, rfl⟩), huv⟩
      exact (domNum_le_of_isDominatingSet hTi).trans card_image_le
    have hsum : ∑ i : Fin 5, #(T.filter (fun x ↦ x.fst = i)) = #T := by
      rw [← card_biUnion]
      · congr 1
        ext ⟨i, v⟩
        simp
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : x.fst = i := (mem_filter.mp hx1).right
        have h2 : x.fst = j := (mem_filter.mp hx2).right
        exact hij (h1.symm.trans h2)
    have h5 : 5 * domNum G ≤ ∑ i : Fin 5, #(T.filter (fun x ↦ x.fst = i)) := by
      calc
        5 * domNum G = ∑ _ : Fin 5, domNum G := by simp
        _ ≤ ∑ i : Fin 5, #(T.filter (fun x ↦ x.fst = i)) :=
          Finset.sum_le_sum fun i _ ↦ hslice i
    omega

/-- **Theorem 2 (`thm:2`) exact search-to-decision recovery:** for any `4`-regular graph `G`,
`W(D_{5G}) / 5 = γ(G)`, and `#(D_{5G}) ≤ 10 * |V|` (words of fixed length `k = 5`). -/
theorem thm_2_exact_domNum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {nb : V → Fin 4 → V} (hnb : IsNbEnum G nb) :
    wordleNum (dictG (fiveCopyNb nb)) / 5 = domNum G ∧
      #(dictG (fiveCopyNb nb)) ≤ 10 * Fintype.card V := by
  obtain ⟨hlo, hhi⟩ := thm_2_sandwich (isNbEnum_fiveCopy hnb)
  rw [domNum_fiveCopy] at hlo hhi
  refine ⟨by omega, ?_⟩
  have hcard := dictG_card_le (fiveCopyNb nb)
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  omega

/-- **Corollary (`1 + 1/390`-inapproximability gap transfer):** any `(1 + α)`-approximation `ℓ`
to `W(D_G)` satisfies `γ(G) ≤ ℓ ≤ (1 + α) * (γ(G) + 4)`. -/
theorem cor_inapprox_390 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {nb : V → Fin 4 → V} (hnb : IsNbEnum G nb)
    {ℓ : ℕ} {α : ℚ} (hα : 0 ≤ α)
    (hlo : wordleNum (dictG nb) ≤ ℓ)
    (hhi : (ℓ : ℚ) ≤ (1 + α) * (wordleNum (dictG nb) : ℚ)) :
    domNum G ≤ ℓ ∧ (ℓ : ℚ) ≤ (1 + α) * ((domNum G : ℚ) + 4) := by
  obtain ⟨hs_lo, hs_hi⟩ := thm_2_sandwich hnb
  refine ⟨hs_lo.trans hlo, ?_⟩
  have h1 : (wordleNum (dictG nb) : ℚ) ≤ (domNum G : ℚ) + 4 := by
    exact_mod_cast hs_hi
  have hpos : (0 : ℚ) ≤ 1 + α := by linarith
  exact hhi.trans (mul_le_mul_of_nonneg_left h1 hpos)

end

end Papers.arxiv_2203_16713
