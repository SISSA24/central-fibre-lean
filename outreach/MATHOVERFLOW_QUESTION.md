# MathOverflow Question Draft

**Title:** Is it known that central half-cardinality fibres maximize multiplicity in $\{0,1\}^3$ but fail in $\{0,1\}^4$?

**Tags:** `co.combinatorics`, `pr.probability`, `discrete-geometry`, `subset-sum`

---

Let $A = (a_1, \dots, a_N)$ be a finite multiset of vectors in $\{0,1\}^d$ with $N$ even. For $y \in \mathbb{Z}^d$, let $F_A(y)$ denote the number of labelled index subsets $I \subseteq \{1,\dots,N\}$ of cardinality $|I| = N/2$ such that $\sum_{i \in I} a_i = y$.

Write $c = \frac{1}{2}\sum_{i=1}^N a_i$. Suppose the central fibre is accessible, i.e., $c \in \mathbb{Z}^d$ and $F_A(c) > 0$. Consider the statement $\mathrm{CF}_d$:
$$F_A(y) \le F_A(c) \qquad \text{for all } y \in \mathbb{Z}^d.$$

I have a machine-verified (Lean 4.28.0, standard axioms only) proof and counterexamples establishing a sharp threshold between $d = 3$ and $d = 4$:

1. **$\mathrm{CF}_3$ is true** for every finite multiset in $\{0,1\}^3$.
2. **$\mathrm{CF}_4$ fails minimally at $N = 8$:** the multiset
   $$\{(1,1,1,0),\ (1,0,0,1),\ (0,1,0,1),\ (0,0,1,0),\ (1,1,0,0)^{\times 2},\ (0,0,1,1)^{\times 2}\}$$
   has $F_A(2,2,2,2) = 2 < 4 = F_A(3,2,2,2) = F_A(1,2,2,2)$.
3. **$\mathrm{CF}_d$ fails for all $d \ge 4$**, via an $8$-column dressing of any twisted affine plane, and also in $\{0,1\}^4$ without any binary $4$-cycle (a $6$-vertex Hadamard-$3$ core plus one repeated pair gives $F_A(c) = 2 < 3$).
4. In $d = 4$, the ratio $R_4(N) = \sup_A \max_y F_A(y)/F_A(c)$ is uniformly bounded in $N$ (by Dickson's lemma on minimal accessible parity cores), and an explicit infinite family of length $10 + 2m$ achieves exact ratio $6$ for all $m \ge 0$.

Preprint and Lean 4.28.0 formalization: https://github.com/SISSA24/central-fibre-lean / https://doi.org/10.5281/zenodo.25399147.

**Questions:**
1. Is this exact threshold ($d = 3$ true, $d = 4$ false with $8$-column counterexample) already known in the literature—perhaps in the language of contingency tables with fixed margins, discrete tomography, signed subset sums, or discrete Anderson-type inequalities?
2. Is the following generalization known or open: for a support $S \subseteq \{0,1\}^d$, does central fibre maximality hold for all multiplicities supported on $S$ (with accessible centre) if and only if every circuit (minimal linear dependence) of the augmented vectors $\{(p,1) : p \in S\}$ has excess $\sum_g (|w_g|-1) \le 1$?

*(Note: I am an independent researcher; AI tools assisted in exploring this problem and drafting Lean tactics, while all proved statements are verified by the Lean 4.28.0 kernel.)*

— Aissa EL Moussaoui
