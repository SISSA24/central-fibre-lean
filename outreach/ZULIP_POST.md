# Leanprover Zulip Post Draft

**Stream:** `#announce` (or `#maths`)  
**Topic:** `Central Fibre Maximality on {0,1}^d (Lean 4.28.0: d=3 true, d≥4 false)`

---

Hi all,

I'd like to share a standalone Lean `v4.28.0` formalization studying a simple combinatorial question on half-cardinality subset sums in the hypercube `{0,1}^d`.

**Question.** Given a finite list $A = (a_1, \dots, a_N)$ of vectors in $\{0,1\}^d$, define the centred signed score of a choice of indices $I \subseteq \{1,\dots,N\}$ as $(2\sum_{i\in I} a_i - \sum a_i,\; 2|I| - N) \in \mathbb{Z}^{d+1}$. Let `fibre A t` count the labelled choices with score `t`. Restricting to half-cardinality targets (`t 3 = 0` for $d=3$), if the central fibre is accessible (`0 < fibre A 0`), is it always maximal?

**Main theorem (`CF028.cf3`):**
```lean
theorem cf3 (A : Cube) (t : Score) (half_cardinality : t 3 = 0)
    (centre_accessible : 0 < fibre A 0) : fibre A t ≤ fibre A 0
```
So the answer is **yes for all finite lists in `{0,1}^3`**.

The repository also formalizes:
- A minimal 8-column counterexample in `{0,1}^4` (`CentralFibre.example_weights`, central fibre `2 < 4`).
- `CF030.T` / `CF030.T_exactSupport`: every twisted affine plane in dimension `d ≥ 4` admits an 8-column dressing failing central maximality (`2 < 4`).
- `CFNHoleFree.hereditary_hole_free_domination`: on any 2-torsion-free abelian group, absence of hereditary central holes implies central maximality; plus `CFNHoleFree.A_H6_fails_CF4` & `H6_no_4cycle`, an 8-column counterexample in `{0,1}^4` (`2 < 3`) with zero binary 4-cycles (no twisted affine plane).
- `CFNUniformR4.chatgpt_core_bound` & `W6_family_ratio_6`: the uniform Dickson-core bound in any 2-torsion-free abelian group, and an explicit infinite family of length `10 + 2m` in `{0,1}^4` with exact ratio `6`.

All 12 audited declarations compile cleanly with zero `sorry`/`admit`/`native_decide`, using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Repository (with green CI):** https://github.com/SISSA24/central-fibre-lean
- **Archived Release & DOI (Zenodo):** https://doi.org/10.5281/zenodo.25399147

*(Disclosure: I'm an independent researcher; AI models assisted with exploration, proof structuring, and Lean tactic drafting, and all results are kernel-checked in Lean 4.28.0.)*

I would greatly appreciate:
1. A sanity check on the theorem statement and definitions (`CF028.cf3` in `CentralFibre/CF3.lean`).
2. Any pointer if this sharp `d=3` vs `d=4` threshold is already known under another name (e.g., contingency tables, discrete tomography, or signed subset sums).

Thanks in advance!

— Aissa EL Moussaoui
