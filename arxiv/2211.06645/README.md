# A $\delta$-First Whitehead Lemma (`arXiv:2211.06645`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Arezoo Zohrabi and Pasha Zusmanovich, *"A $\delta$-first Whitehead
Lemma"* (`arXiv:2211.06645`, *J. Algebra* **573** (2021), 476–491), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor statement discrepancies observed while formalizing Arezoo Zohrabi and
Pasha Zusmanovich, *"A $\delta$-first Whitehead Lemma"* (`arXiv:2211.06645`, *J. Algebra* **573**
(2021), 476–491)—together with their exact resolutions and compiling Lean 4 counterexamples in
[`Papers/arxiv_2211_06645/Counterexamples.lean`](Papers/arxiv_2211_06645/Counterexamples.lean)—as well
as implicit finite-dimensionality hypotheses made explicit in Lemmas 1, 3–5, and 7. None of these
discrepancies affects the proof of Lemma 10 or the underlying classification.

---

### 1. Dimension Bound $\dim V \le 3$ in Lemma 8 (Section 2)

- **Source statement (Section 2, Lemma 8)**:
  Let $D$ be a nonzero $\delta$-derivation of a finite-dimensional simple Lie algebra $\mathfrak{g}$
  over an algebraically closed field of characteristic zero, with values in a finite-dimensional
  irreducible $\mathfrak{g}$-module $V$. Assume that there exist nonzero $v \in V$ and $\beta \in R$
  such that $e_\alpha \bullet v = 0$ and $D(e_\alpha) = 0$ for all roots $\alpha \in R$ with
  $\alpha \neq \beta$. The statement concludes both $\mathfrak{g} \simeq \mathfrak{sl}(2)$ and
  $\dim V \le 3$.
- **Note**:
  While $\mathfrak{g} \simeq \mathfrak{sl}(2)$ holds unconditionally (formalized in
  `Papers.arxiv_2211_06645.nonempty_lieEquiv_slFinTwo_of_root_vanishing`), the dimension bound
  $\dim V \le 3$ does not hold in general. In the proof, after normalizing so that $v$ has highest
  weight $\lambda$, the paper writes that $e_\beta^k \bullet v = 0$ for $k \ge 3$. However,
  $e_\beta$ is a negative root vector ($\beta = -\rho$), so $e_\beta^k \bullet v$ vanishes only for
  $k > \lambda(h_\rho)$ rather than $k \ge 3$.
- **Counterexample (`Papers.arxiv_2211_06645.lemma_u_dim_le_three_counterexample`)**:
  Take $K = \overline{\mathbb{Q}}$, $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$ with
  standard basis $\{e, f, h\}$ and diagonal Cartan subalgebra $\mathfrak{h}$, $V = V(3)$ (the
  $4$-dimensional irreducible $\mathfrak{sl}_2$-module with standard basis $\{v_0, v_1, v_2, v_3\}$),
  $\delta = -2/3$, $v = v_0$ (highest-weight vector), $\beta = -\alpha$ (the negative root, with
  root vector $f$), and $D : \mathfrak{sl}_2(\overline{\mathbb{Q}}) \to V(3)$ given by
  $D(e) = 0$, $D(h) = 0$, $D(f) = v_0$ (the weight-$1$ basis element of
  $\mathrm{Der}_{-2/3}(\mathfrak{sl}_2, V(3))$ in Lemma 9(ii)). Then $D \neq 0$ is a
  $(-2/3)$-derivation, $v \neq 0$, and for the unique root $\alpha \neq \beta$ we have
  $e \bullet v_0 = 0$ and $D(e) = 0$, yet $\dim_K V = 4 > 3$.
- **Impact on downstream proofs**:
  In Lemma 10 (Section 4, Cases 2 and 3), Lemma 8 is invoked solely to deduce
  $\mathfrak{g} \simeq \mathfrak{sl}(2)$, which holds without the $\dim V \le 3$ clause.

---

### 2. Invariant Quotient in Main Theorem, Item (i) (Section 1)

- **Source statement (Section 1, Main Theorem, item (i))**:
  Main Theorem item (i) states that $\mathrm{Der}_\delta(\mathfrak{g}, V)$ is nonzero when
  $\delta = 1$, *"in which case $\mathrm{Der}_1(\mathfrak{g}, V) \simeq V$ and consists of inner
  derivations of the form $x \mapsto x \bullet v$ for some $v \in V$."*
- **Note**:
  Every inner derivation $x \mapsto x \bullet v$ vanishes on the invariant submodule
  $V^{\mathfrak{g}} = \{v \in V \mid \forall x \in \mathfrak{g},\, x \bullet v = 0\}$. By
  Whitehead's First Lemma, $\mathrm{Der}_1(\mathfrak{g}, V)$ is canonically isomorphic to the
  quotient $V / V^{\mathfrak{g}}$, which reduces to $V$ if and only if $V^{\mathfrak{g}} = 0$ (for
  example, when $V$ has no trivial direct summands). Moreover, if $V$ is a nonzero trivial
  $\mathfrak{g}$-module ($V = V^{\mathfrak{g}} \neq 0$), then $\mathrm{Der}_1(\mathfrak{g}, V) = 0$.
- **Resolution & Counterexample (`Papers.arxiv_2211_06645.mainTheorem_derOne_equiv_V_counterexample`)**:
  `Papers.arxiv_2211_06645.mainTheorem_derOne_iso` proves that every $1$-derivation is inner,
  $\mathrm{Der}_1(\mathfrak{g}, V) \simeq_K V / V^{\mathfrak{g}}$ unconditionally,
  $\mathrm{Der}_1(\mathfrak{g}, V) \simeq_K V$ when $V^{\mathfrak{g}} = 0$, and
  $\mathrm{Der}_1(\mathfrak{g}, V) \neq 0 \iff V$ is a nontrivial $\mathfrak{g}$-module.
  Over $K = \overline{\mathbb{Q}}$ with $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$ and
  $V = V(2) \oplus V(0)$, $\dim_K \mathrm{Der}_1(\mathfrak{g}, V) = 3$ is nonzero while
  $\dim_K V = 4$, so $\mathrm{Der}_1(\mathfrak{g}, V) \not\simeq_K V$.

---

### 3. Quantifier and Parameter-Coupling Refinement in Main Theorem, Item (ii) (Section 1)

- **Source statement (Section 1, Main Theorem, item (ii))**:
  Main Theorem item (ii) states that for $\delta \neq 1$, $\mathrm{Der}_\delta(\mathfrak{g}, V)$ is
  nonzero if and only if $\delta = -2/n$ ($n \ge 1$), $\delta = 2/(n+2)$ ($n \ge 3$), or
  $\delta = 1/2$, *"and $V$ is decomposable into the direct sum of irreducible $\mathfrak{g}$-modules
  in such a way that each direct summand of $V$ is a nontrivial irreducible module over exactly one
  of the simple direct summands of $\mathfrak{g}$, and a trivial module over the rest of them."*
  Similarly, the direct-sum formulas (`main.tex:122-160`) are written under that assumption on $V$.
- **Note**:
  The literal equivalence in item (ii) fails in both directions:
  - *Forward ($\Rightarrow$) failure*: $\mathrm{Der}_\delta(\mathfrak{g}, V)$ can be nonzero even when
    $V$ contains trivial summands or irreducible summands that are nontrivial over more than one
    simple factor of $\mathfrak{g}$ (by Lemma 1 and Lemma 4, those summands contribute $0$ without
    annihilating matching summands). For instance, over $K = \overline{\mathbb{Q}}$ with
    $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$, $V = V(2) \oplus V(0)$, and
    $\delta = 1/2$, we have $\dim_K \mathrm{Der}_{1/2}(\mathfrak{g}, V) = 1 \neq 0$, yet every
    irreducible direct-sum decomposition of $V$ contains a trivial summand; likewise, for
    $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}}) \times \mathfrak{sl}_2(\overline{\mathbb{Q}})$
    and $V = (V(2) \boxtimes V(0)) \oplus (V(1) \boxtimes V(1))$,
    $\dim_K \mathrm{Der}_{1/2}(\mathfrak{g}, V) = 1 \neq 0$ even though $V(1) \boxtimes V(1)$ is
    nontrivial over both simple summands.
  - *Reverse ($\Leftarrow$) failure*: Conversely, having
    $\delta \in \{-2/n \mid n \ge 1\} \cup \{2/(n+2) \mid n \ge 3\} \cup \{1/2\}$ together with
    every irreducible summand of $V$ being nontrivial over a unique simple summand of $\mathfrak{g}$
    does not make $\mathrm{Der}_\delta(\mathfrak{g}, V)$ nonzero unless $\delta$ matches that
    summand's algebra and representation type. Over $K = \overline{\mathbb{Q}}$ with
    $\mathfrak{g} = \mathfrak{sl}_2(\overline{\mathbb{Q}})$, $V = V(1)$ ($2$-dimensional
    irreducible), and $\delta = 1/2$, every clause of literal item (ii) holds, yet
    $\mathrm{Der}_{1/2}(\mathfrak{sl}_2(\overline{\mathbb{Q}}), V(1)) = 0$ (similarly for
    $\mathfrak{g} = \mathfrak{sl}_3(\overline{\mathbb{Q}})$, $V = K^3$, and $\delta = -2$).
- **Resolution & Counterexample (`Papers.arxiv_2211_06645.mainTheorem_nonvanishing_item_ii_counterexample`)**:
  `Papers.arxiv_2211_06645.mainTheorem_nonvanishing_iff` (`Papers/arxiv_2211_06645/MainTheorem.lean`)
  preserves exact equivalence by replacing *"each direct summand of $V$"* with an existential over
  an irreducible decomposition $V = \bigoplus_j W_j$ (*there exists* an irreducible summand $W_j$
  and simple summand $S_i$ such that $W_j$ is nontrivial and irreducible over $S_i$ and trivial over
  $S_\ell$ for $\ell \neq i$) coupled directly to $\delta$ ($S_i \simeq \mathfrak{sl}_2$ and
  $W_j \simeq V(n)$ when $\delta = -2/n$ with $n \ge 1$ or $\delta = 2/(n+2)$ with $n \ge 3$, or
  $W_j \simeq S_i$ when $\delta = 1/2$). Correspondingly,
  `Papers.arxiv_2211_06645.mainTheorem_directSum_formulas` generalizes the direct-sum and dimension
  formulas (`main.tex:122-160`) to arbitrary finite-dimensional $V$ by indexing over matching pairs
  `(i, j)`. Both failure directions for $V = V(2) \oplus V(0)$ and $V = V(1)$ over
  $\mathfrak{sl}_2(\overline{\mathbb{Q}})$ at $\delta = 1/2$ are formally proved in
  `Papers.arxiv_2211_06645.mainTheorem_nonvanishing_item_ii_counterexample`.

---

### 4. Explicit Finite-Dimensionality Hypotheses in Lemmas 1, 3–5, and 7 (Section 2)

- **Lemma 1 (`[Fintype ι]` vs. `[Module.Finite R L]`)**:
  In [`Papers/arxiv_2211_06645/Auxiliary.lean`](Papers/arxiv_2211_06645/Auxiliary.lean),
  `derDeltaDirectSumEquiv` and `derDeltaIsInternalEquiv` formalize the finite-index decomposition for
  `[Fintype ι]` and an arbitrary Lie algebra `L`, while `derDeltaDirectSumEquivOfFinite` and
  `derDeltaIsInternalEquivOfFinite` formalize the arbitrary-index decomposition for a finitely
  generated `R`-module Lie algebra `[Module.Finite R L]`. When both the index set `ι` and the Lie
  algebra `L` are infinite-dimensional, Lemma 1 fails:
  `Papers.arxiv_2211_06645.lemma_dirsum_infinite_counterexample` in
  [`Papers/arxiv_2211_06645/Counterexamples.lean`](Papers/arxiv_2211_06645/Counterexamples.lean)
  exhibits an infinite-dimensional abelian Lie algebra `H = InfAbelianLie ℚ` and countable family
  of $1$-dimensional modules `V n = InfCoordMod ℚ n` over $\mathbb{Q}$ for which
  $\mathrm{Der}_1(H, \bigoplus_n V_n)$ is uncountable whereas $\bigoplus_n \mathrm{Der}_1(H, V_n)$
  is countable.
- **Lemmas 3 and 4 (`[FiniteDimensional K (V j)]`)**:
  In [`Papers/arxiv_2211_06645/Auxiliary.lean`](Papers/arxiv_2211_06645/Auxiliary.lean) and
  [`Papers/arxiv_2211_06645/TensorDerivations.lean`](Papers/arxiv_2211_06645/TensorDerivations.lean),
  `derDeltaPullbackInlEquiv`, `derDeltaPullbackInrEquiv`, `derDeltaExtTensorProdEquiv`,
  `derDeltaIterExtTensorPiEquiv`, and the Lemma 4 specializations
  (`derDeltaIterExtTensorPi_eq_bot_of_all_trivial`, `derDeltaIterExtTensorPi_eq_bot_of_two_nontrivial`,
  `derDeltaIterExtTensorPiEquivSingle`) include `[FiniteDimensional K (V j)]` on the tensor factors.
  This finite-dimensionality hypothesis supports the dual-basis identification
  $\mathrm{Der}_\delta(L_1, V_1 \otimes V_2) \simeq \mathrm{Der}_\delta(L_1, V_1) \otimes V_2$
  and holds throughout the finite-dimensional setting of the Main Theorem. All three Lemma 4
  declarations hold over an arbitrary field `K` (without algebraic closure), and
  `derDeltaIterExtTensorPiEquivSingle` states the target space as $\mathrm{Der}_\delta(L_k, V_k)$
  (clarifying the omitted subscript $\delta$ in Lemma 4(ii) of the source preprint).
- **Lemma 5 (`[Module.Finite R L]`)**:
  `derDeltaGradedWeightSubmodule` and `derDeltaGradedIsInternal` in
  [`Papers/arxiv_2211_06645/Auxiliary.lean`](Papers/arxiv_2211_06645/Auxiliary.lean) include
  `[Module.Finite R L]`, ensuring that every linear map $D : L \to V$ into an abelian-group-graded
  module decomposes into finitely many homogeneous weight components so that
  $\mathrm{Der}_\delta(L, V) = \bigoplus_{\alpha \in G} \mathrm{Der}_\delta^\alpha(L, V)$. Without
  finite generation of $L$, Lemma 5 fails even over $K = \overline{\mathbb{Q}}$ and at $\delta = 1$:
  `Papers.arxiv_2211_06645.lemma_grad_infinite_counterexample` in
  [`Papers/arxiv_2211_06645/Counterexamples.lean`](Papers/arxiv_2211_06645/Counterexamples.lean)
  exhibits a $\mathbb{Z}$-graded abelian Lie algebra `InfAbelianLie K` acting trivially on itself
  with $D(e_n) = e_{2n}$ outside the direct sum of its homogeneous weight subspaces.
- **Lemma 7 (`[FiniteDimensional K V]` or `[FiniteDimensional K H]`)**:
  In [`Papers/arxiv_2211_06645/Auxiliary.lean`](Papers/arxiv_2211_06645/Auxiliary.lean),
  `exists_add_inner_abelian_semisimple` assumes `[FiniteDimensional K V]` (for an arbitrary abelian
  Lie algebra `H`), and `exists_add_inner_abelian_semisimple_of_finiteDimensional_lieAlgebra` assumes
  `[FiniteDimensional K H]` (for an arbitrary, possibly infinite-dimensional semisimple `H`-module
  `V`); both hold over an arbitrary field `K` (no `[IsAlgClosed K]` hypothesis is required), with
  semisimplicity formalized via `[ComplementedLattice (LieSubmodule K H V)]`. When neither `H` nor
  `V` is finite-dimensional, Lemma 7 fails even over $K = \overline{\mathbb{Q}}$ and at $\delta = 1$:
  `Papers.arxiv_2211_06645.lemma_abelian_infinite_counterexample` in
  [`Papers/arxiv_2211_06645/Counterexamples.lean`](Papers/arxiv_2211_06645/Counterexamples.lean)
  exhibits the infinite-dimensional abelian Lie algebra `InfAbelianLie K` acting coordinatewise on
  the infinite-dimensional semisimple module `InfPointwiseMod K` with $1$-derivation $D(x) = x$ not
  of the form $\varphi(x) + x \bullet v$.

## Source & Attribution

- **Title**: *A $\delta$-first Whitehead Lemma*
- **Author(s)**: Arezoo Zohrabi, Pasha Zusmanovich
- **Copyright**: Copyright © 2021 Arezoo Zohrabi, Pasha Zusmanovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.06645 (`arXiv:2211.06645v2`); DOI: https://doi.org/10.1016/j.jalgebra.2020.12.040; *Journal of Algebra* **573** (2021), 476–491
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Let $K$ be a field, $L$ a Lie algebra over $K$, $V$ an $L$-module, and $\delta \in K$. A $K$-linear
map $D : L \to V$ is a *$\delta$-derivation* if
$$D([x, y]) = \delta (x \bullet D(y) - y \bullet D(x)) \quad \text{for all } x, y \in L.$$
This repository formalizes the entire deductive chain of the paper (Sections 1–5, Lemmas 1–10, and
the Main Theorem) on canonical `Mathlib`, `TauCeti`, and `PaperLib` Lie-theoretic carriers under
standard Lean axioms:

- **Auxiliary structural results (Section 2, Lemmas 1–8)**: target direct-sum decompositions,
  source direct-product decompositions, tensor products of modules over direct sums of perfect Lie
  algebras, specialization to irreducible tensor factors, weight-space grading of
  $\delta$-derivations over abelian-group gradings, $1/2$-derivations of simple Lie algebras into
  irreducible modules, $\delta$-derivations of abelian Lie algebras into semisimple modules, and the
  root-vanishing characterization $\mathfrak{g} \simeq \mathfrak{sl}_2$.
- **Complete classification for $\mathfrak{sl}_2(K)$ (Section 3, Lemma 9)**: vanishing outside
  $\delta \in \{1, -2/n, 2/(n+2)\}$ ($n \ge 1$), inner derivations at $\delta = 1$ ($\dim = n + 1$),
  explicit $(n + 3)$-element basis at $\delta = -2/n$ ($n \ge 1$), and explicit $(n - 1)$-element
  basis at $\delta = 2/(n+2)$ ($n \ge 2$).
- **Rigidity for simple $\mathfrak{g} \not\simeq \mathfrak{sl}_2(K)$ (Section 4, Lemma 10)**: over
  an algebraically closed field of characteristic zero, any nonzero $\delta$-derivation with
  $\delta \neq 1$ into a finite-dimensional irreducible module forces $\delta = 1/2$, $V$ isomorphic
  to the adjoint module $\mathfrak{g}$, and $D$ a nonzero scalar multiple of the module
  isomorphism.
- **Main Theorem & direct-sum formulas (Sections 1 & 5)**: complete nonvanishing criterion for
  $\mathrm{Der}_\delta(\mathfrak{g}, V)$ for arbitrary finite-dimensional semisimple $\mathfrak{g}$
  and finite-dimensional $V$, the $\delta = 1$ isomorphism
  $\mathrm{Der}_1(\mathfrak{g}, V) \simeq V / V^{\mathfrak{g}}$, explicit direct-sum
  decompositions, dimension formulas, and $\delta = 1/2$ adjoint-isomorphism spanning statements
  at $\delta = -2/n$ ($n \ge 1$), $\delta = 2/(n+2)$ ($n \ge 3$), and $\delta = 1/2$, plus a
  concrete non-degenerate witness on $\mathfrak{sl}_2(\overline{\mathbb{Q}}) \times
  \mathfrak{sl}_2(\overline{\mathbb{Q}})$ acting on $V(3) \boxtimes V(0)$.
- **Source discrepancies & formal counterexamples**: see `## Formalization Notes` and
  [`Papers/arxiv_2211_06645/Counterexamples.lean`](Papers/arxiv_2211_06645/Counterexamples.lean).

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2211_06645/TensorDerivations.lean`](Papers/arxiv_2211_06645/TensorDerivations.lean) | Section 2 (Lemma 3) | Tensor-product factorizations and compatibility vanishing for $\delta$-derivations |
| [`Papers/arxiv_2211_06645/Auxiliary.lean`](Papers/arxiv_2211_06645/Auxiliary.lean) | Section 2 (Lemmas 1–8) | Direct sums/products, tensor products over perfect sums, grading, $1/2$-derivations, abelian Lie algebras, root-vanishing $\mathfrak{sl}_2$ lemma |
| [`Papers/arxiv_2211_06645/Sl2Case.lean`](Papers/arxiv_2211_06645/Sl2Case.lean) | Section 3 (Lemma 9) | Complete classification, explicit bases, and dimensions for $\mathrm{Der}_\delta(\mathfrak{sl}_2(K), V(n))$ |
| [`Papers/arxiv_2211_06645/HigherRank.lean`](Papers/arxiv_2211_06645/HigherRank.lean) | Section 4 (Lemma 10) | Cartan/weight-space rigidity for simple $\mathfrak{g} \not\simeq \mathfrak{sl}_2(K)$ |
| [`Papers/arxiv_2211_06645/SemisimpleAssembly.lean`](Papers/arxiv_2211_06645/SemisimpleAssembly.lean) | Section 5 (Part I) | Simple and semisimple irreducible classification for $\delta \neq 1$ |
| [`Papers/arxiv_2211_06645/MainTheorem.lean`](Papers/arxiv_2211_06645/MainTheorem.lean) | Sections 1 & 5 (Part II) | Main Theorem (`δ = 1`, nonvanishing iff, direct-sum formulas) and intended-domain witness |
| [`Papers/arxiv_2211_06645/Counterexamples.lean`](Papers/arxiv_2211_06645/Counterexamples.lean) | Formalization Notes | Compiling counterexamples for Lemma 8 ($\dim V \le 3$), Main Theorem items (i)–(ii), and infinite-dimensional Lemmas 1, 5, 7 |

## Paper-to-Lean Correspondence

| Paper Item | Lean Declaration (`namespace Papers.arxiv_2211_06645`) |
|:--- |:--- |
| Definition of $\delta$-derivation (Section 1, Eq. (1)) | `LieModule.IsDeltaDerivation`, `LieModule.deltaDerivationSubmodule` (in `PaperLib.Algebra.Lie.DeltaDerivation.Module`) |
| Main Theorem, item (i), $\delta = 1$ (Section 1) | `mainTheorem_derOne_iso` (`MainTheorem.lean`), `mainTheorem_derOne_equiv_V_counterexample` (`Counterexamples.lean`) |
| Main Theorem, nonvanishing criterion (Section 1) | `mainTheorem_nonvanishing_iff` (`MainTheorem.lean`), `mainTheorem_nonvanishing_item_ii_counterexample` (`Counterexamples.lean`) |
| Main Theorem, direct-sum & dimension formulas (Section 1) | `IsNegTwoDivNMatch`, `IsTwoDivNAddTwoMatch`, `IsHalfMatch`, `mainTheorem_directSum_formulas` (`MainTheorem.lean`) |
| Lemma 1 (Section 2) | `derDeltaDirectSumEquiv`, `derDeltaIsInternalEquiv`, `derDeltaDirectSumEquivOfFinite`, `derDeltaIsInternalEquivOfFinite` (`Auxiliary.lean`), `lemma_dirsum_infinite_counterexample` (`Counterexamples.lean`) |
| Lemma 2 (Section 2) | `derDeltaProdEquiv`, `derDeltaProdEquivOfNeZero` (`Auxiliary.lean`) |
| Lemma 3 (Section 2) | `derDeltaPullbackInlEquiv`, `derDeltaPullbackInrEquiv` (`TensorDerivations.lean`), `derDeltaExtTensorProdEquiv`, `derDeltaIterExtTensorPiEquiv` (`Auxiliary.lean`) |
| Lemma 4 (Section 2) | `derDeltaIterExtTensorPi_eq_bot_of_all_trivial`, `derDeltaIterExtTensorPi_eq_bot_of_two_nontrivial`, `derDeltaIterExtTensorPiEquivSingle` (`Auxiliary.lean`) |
| Lemma 5 (Section 2) | `derDeltaGradedWeightSubmodule`, `derDeltaGradedIsInternal` (`Auxiliary.lean`), `lemma_grad_infinite_counterexample` (`Counterexamples.lean`) |
| Lemma 6 (Section 2) | `nonempty_lieModuleEquiv_adjoint_of_half_der` (`Auxiliary.lean`) |
| Lemma 7 (Section 2) | `exists_add_inner_abelian_semisimple`, `exists_add_inner_abelian_semisimple_of_finiteDimensional_lieAlgebra` (`Auxiliary.lean`), `lemma_abelian_infinite_counterexample` (`Counterexamples.lean`) |
| Lemma 8 (Section 2) | `nonempty_lieEquiv_slFinTwo_of_root_vanishing` (`Auxiliary.lean`), `lemma_u_dim_le_three_counterexample` (`Counterexamples.lean`) |
| Lemma 9 (Section 3) | `slFinTwo_deltaDerivationSubmodule_eq_bot_of_ne`, `slFinTwo_derOne_eq_inner`, `slFinTwo_derOne_finrank`, `sl2NegTwoDivNBasis`, `slFinTwo_derNegTwoDivN_finrank`, `sl2TwoDivNAddTwoBasis`, `slFinTwo_derTwoDivNAddTwo_finrank`, `slFinTwo_irred_delta_classification` (`Sl2Case.lean`) |
| Lemma 10 (Section 4) | `simple_not_sl2_delta_classification`, `simple_not_sl2_deltaDerivationSubmodule_eq_bot_of_ne`, `simple_not_sl2_half_finrank_eq_one`, `simple_not_sl2_half_eq_bot_of_isEmpty_equiv` (`HigherRank.lean`) |
| Section 5 irreducible assembly | `simple_irred_delta_classification`, `semisimple_irred_delta_classification` (`SemisimpleAssembly.lean`) |
| Section 6 Conjecture (positive characteristic) | Open conjecture discussed in prose; out of scope for the characteristic-zero main theorem |
