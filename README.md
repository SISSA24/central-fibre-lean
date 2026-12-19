# Central Fibre Maximality for Half-Cardinality Subsets of {0,1}^d

[![Lean 4 Build & Axiom Check](https://github.com/SISSA24/central-fibre-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/SISSA24/central-fibre-lean/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25399146.svg)](https://doi.org/10.5281/zenodo.25399146)

A Lean 4.28.0 formalization and preprint studying when the central (balanced) fibre maximizes the number of half-cardinality subsets of a finite multiset in `{0,1}^d`.

- **Author:** Aissa EL Moussaoui (Independent Researcher)
- **DOI (all versions, concept):** [10.5281/zenodo.25399146](https://doi.org/10.5281/zenodo.25399146) · v1.0.0: [10.5281/zenodo.25399147](https://doi.org/10.5281/zenodo.25399147) · v1.0.1: [10.5281/zenodo.25399667](https://doi.org/10.5281/zenodo.25399667) · v1.1.0 (latest): [10.5281/zenodo.25421728](https://doi.org/10.5281/zenodo.25421728)
- **Toolchain:** Lean `v4.28.0` / Mathlib `v4.28.0`
- **License:** MIT
- **Status:** Complete, zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)

---

## Problem Statement

Let $A = (a_1, \dots, a_N)$ be a finite list (multiset) of binary vectors in $\{0,1\}^d$. For any index subset $I \subseteq \{1,\dots,N\}$, define its **centred signed score**
$$\left(2\sum_{i\in I} a_i - \sum_{i=1}^N a_i,\; 2|I| - N\right) \in \mathbb{Z}^{d+1}.$$

The **fibre** $F_A(t)$ counts the labelled index subsets $I$ with score $t$. Setting the last coordinate to $0$ restricts to **half-cardinality subsets** ($|I| = N/2$, so $N$ must be even), and the score $0$ corresponds to the exact **central fibre** where every coordinate sum equals $\frac{1}{2}\sum_{i=1}^N a_i$.

Define property $\mathrm{CF}_d$: whenever the central fibre is accessible ($F_A(0) > 0$), it achieves the maximum over all half-cardinality fibres:
$$F_A(t) \le F_A(0) \qquad \text{for all } t \text{ with } t_{d+1} = 0.$$

---

## Main Formalized Results

This repository proves a sharp dimensional threshold between $d = 3$ and $d = 4$, together with structural results explaining both the failure mechanism and uniform boundedness in dimension $4$:

1. **$\mathrm{CF}_3$ holds universally (`CF028.cf3`).** For every finite list of vectors in $\{0,1\}^3$ with nonempty central fibre, every half-cardinality fibre has size at most the central fibre.
2. **$\mathrm{CF}_4$ fails minimally at 8 columns (`CentralFibre.example_weights`).** An explicit 8-column multiset in $\{0,1\}^4$ has central fibre $2$ and competing half-cardinality fibres of size $4$ (ratio $2$).
3. **Failure for every $d \ge 4$ (`CF030.T`, `CF030.T_exactSupport`).** Every twisted affine plane (a 4-element subset of $\{0,1\}^d$ whose coordinate rows are even and realize all three non-trivial balanced 2-2 partitions) admits an 8-column dressing by two pairs with central fibre $2$ and a half-cardinality competitor of size $4$.
4. **Hole-free domination and twisted-plane-free failure (`CFNHoleFree.hereditary_hole_free_domination`, `CFNHoleFree.A_H6_fails_CF4`).** On any 2-torsion-free abelian group, absence of hereditary central holes guarantees central maximality for all targets. Conversely, in $\{0,1\}^4$, an 8-column multiset built on a 6-vertex Hadamard-3 core ($H_6$) violates $\mathrm{CF}_4$ ($2 < 3$) with **zero** binary 4-cycles (hence zero twisted affine planes).
5. **Uniform core bound and infinite ratio-6 family in $d = 4$ (`CFNUniformR4.chatgpt_core_bound`, `CFNUniformR4.W6_family_ratio_6`).** On any 2-torsion-free abelian group, paired elements obey the autocorrelation inequality $E_\beta(s) \le E_\beta(0)$ and the Dickson-core bound $T_{\alpha+2\beta}(s)\,T_\alpha(0) \le 2^{|\alpha|}\,T_{\alpha+2\beta}(0)$ (implying $R_4(n) = \sup_A \max_t F_A(t)/F_A(0)$ is uniformly bounded in $n$ over finite alphabets). Moreover, an explicit infinite family $W_{6,m}$ of length $10 + 2m$ in $\{0,1\}^4$ achieves exact ratio $6$ for every $m \in \mathbb{N}$, so $\sup_{n} R_4(n) \ge 6$.
6. **Excess-zero supports, all dimensions (`ExcessZero.central_maximal`, new in v1.1.0).** If every circuit (minimal linear dependence) of a finite set $S$ of integer vectors admits a relation with all nonzero coefficients $\pm 1$, then for every list on $S$ with $T(0) > 0$ and every target $s$, $T(s) \le T(0)$. For augmented supports $\{(p,1) : p \in S\}$, $S \subseteq \{0,1\}^d$, this proves central fibre maximality on all excess-zero supports in every dimension, i.e. the excess-zero case of open problem 1.

---

## Lean Module Map & Axiom Audit

| Result | Lean File | Declaration | Axioms |
|---|---|---|---|
| $\mathrm{CF}_3$ (main theorem) | `CentralFibre/CF3.lean` | `CF028.cf3` | `[propext, Classical.choice, Quot.sound]` |
| $\mathrm{CF}_3$ foundational library | `CentralFibre/CF3History.lean` | (imported by `CF3.lean`) | standard only |
| Minimal 8-column $\mathrm{CF}_4$ counterexample | `CentralFibre/CF4Counterexample.lean` | `CentralFibre.example_weights` | `[propext]` |
| Autocorrelation bound | `CentralFibre/CF4Counterexample.lean` | `CentralFibre.central_autocorrelation_bound` | `[propext, Classical.choice, Quot.sound]` |
| Signed-count lifting | `CentralFibre/Torsion.lean` | (imported by `TheoremT.lean`) | standard only |
| Theorem T ($d \ge 4$) | `CentralFibre/TheoremT.lean` | `CF030.T`, `CF030.T_exactSupport` | `[propext, Classical.choice, Quot.sound]` |
| Recombination identity | `CentralFibre/HoleFree.lean` | `CFNHoleFree.recomb_signed_eq` | `[propext, Quot.sound]` |
| Hole-free domination | `CentralFibre/HoleFree.lean` | `CFNHoleFree.hereditary_hole_free_domination` | `[propext, Quot.sound]` |
| Hadamard-3 $\mathrm{CF}_4$ counterexample (no 4-cycle) | `CentralFibre/HoleFree.lean` | `CFNHoleFree.A_H6_fails_CF4` | `[propext, Quot.sound]` |
| Zero binary 4-cycles in $H_6$ | `CentralFibre/HoleFree.lean` | `CFNHoleFree.H6_no_4cycle` | `[]` (no axioms) |
| Autocorrelation inequality (2-torsion-free) | `CentralFibre/UniformBoundR4.lean` | `CFNUniformR4.signed_double_le_zero` | `[propext, Quot.sound]` |
| Dickson-core master bound | `CentralFibre/UniformBoundR4.lean` | `CFNUniformR4.chatgpt_core_bound` | `[propext, Quot.sound]` |
| Infinite ratio-6 family in $\{0,1\}^4$ | `CentralFibre/UniformBoundR4.lean` | `CFNUniformR4.W6_family_ratio_6` | `[propext, Classical.choice, Quot.sound]` |
| Excess-zero supports (all dimensions) | `CentralFibre/ExcessZero.lean` | `ExcessZero.central_maximal` | `[propext, Classical.choice, Quot.sound]` |

See [`VERIFICATION_LOG.txt`](VERIFICATION_LOG.txt) for the exact `#print axioms` output captured under Lean `v4.28.0`. Note that `HoleFree.lean` and `UniformBoundR4.lean` are completely self-contained and require no Mathlib imports; `ExcessZero.lean` imports only `HoleFree.lean`.

---

## Reproduction

### Standard Lake build (Linux / macOS / Windows)

```bash
lake exe cache get
lake build
lake env lean CentralFibre.lean
```

### Offline Windows verification (using a prebuilt Mathlib v4.28.0 runtime)

```powershell
powershell -ExecutionPolicy Bypass -File scripts/verify_offline.ps1 -LabRoot "C:\GOLDBACH_AI_LAB"
```

---

## Preprint

The accompanying LaTeX manuscript is in [`paper/central_fibre.tex`](paper/central_fibre.tex) with verified bibliography [`paper/references.bib`](paper/references.bib).

---

## Methodology, Prior Art, and Open Problems

- **Methodology & AI transparency:** This work was directed by an independent researcher. AI models were used to assist exploration, conjecturing, proof structuring, and Lean tactic drafting. Every mathematical claim listed in the table above is verified independently by the Lean `v4.28.0` kernel with zero `sorry`, zero `admit`, zero `native_decide`, and standard axioms only.
- **Prior art caveat:** Public literature searches across combinatorics, Littlewood–Offord theory, discrete log-concavity, and discrete convex analysis did not locate the exact sharp $d=3$ vs $d=4$ threshold formalized here. However, because related statements may appear under different terminology (e.g., contingency tables, discrete tomography, or signed subset sums), the author explicitly invites specialists to report any prior reference.
- **Open problems:**
  1. **Circuit-excess characterization (Conjecture E / E'):** For a support $S \subseteq \{0,1\}^d$, does central fibre maximality hold for all multiplicities supported on $S$ if and only if every minimal linear dependence (circuit) among the augmented vectors $\{(p,1) : p \in S\}$ has excess $\sum_g (|w_g| - 1) \le 1$? The excess-zero case of the sufficiency direction is proven in v1.1.0 (`ExcessZero.central_maximal`); excess 1 remains open for $d \ge 4$. Correction (v1.1.0): the $1348$ circuits of $\{0,1\}^4$ have excess $0$, $1$, $2$ and $4$ (multiplicities $532$, $160$, $496$, $160$); none has excess $3$, contrary to v1.0.0–v1.0.1 of the preprint.
  2. **Sharp constant in dimension 4:** Determine the exact value of $\sup_{n \ge 2\text{ even}} R_4(n)$. The formalized family gives $\ge 6$, while Dickson-core bounds show it is finite (non-formalized computational certificates currently narrow the upper bound to $\sqrt{3465} \approx 58.86$).
