# Green89MajorityLowerBound

A Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization of the linear codimension lower bound for subspace stability of the strict majority set (`Green89.green_89.variants.majority_lower_bound`), extracted from `GreensOpenProblems/89.lean` in Formal Conjectures and prepared for the [Palomar Registry](https://palomar-registry.org/).

## Mathematical Result

In Problem 89 of *100 Open Problems* ([Gr26]), Ben Green asks how small a codimension budget suffices to find an $\varepsilon$-codimension-1-stable linear subspace $V \le \mathbb{F}_2^n$ for an arbitrary subset $A \subseteq \mathbb{F}_2^n$. Following Iyer and Whitmeyer ([IW23, Lemma 4.11]), the strict majority set
$$A_n = \{x \in \mathbb{F}_2^n \mid 2\,\mathrm{wt}(x) > n\}$$
in odd ambient dimension $n$ witnesses a linear lower bound $\mathrm{codim}(V) \ge c / \varepsilon$:

```lean
theorem Green89.green_89.variants.majority_lower_bound :
    ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ n : ℕ, Odd n ∧
      ∀ V : Submodule (ZMod 2) (𝔽₂ n),
        IsCodimOneStable {x | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card} V ε →
          c / ε ≤ ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ)
```

## Proof Architecture

The proof avoids square roots, real analytic approximations, and central binomial asymptotics by combining an information-set coordinate bijection with polynomial 2nd/4th Rademacher moment bounds and an odd-square dimension choice:

- `Green89MajorityLowerBound/CoordEquiv.lean`: Proves that every subspace $V \le \mathbb{F}_2^n$ admits a coordinate subset $I \subseteq \mathrm{Fin}\,n$ of cardinality $d = \mathrm{finrank}_{\mathbb{F}_2}(V)$ onto which coordinate restriction $V \to (\mathbb{F}_2)^I$ is a bijection, bounds the number of identically zero coordinates on $V$ by $k = n - d$, and establishes the codimension-1 hyperplane decomposition $V \simeq (V \cap \{x_i = 0\}) \times \mathbb{F}_2$ for every non-vanishing coordinate $i$.
- `Green89MajorityLowerBound/Moments.lean`: Computes the exact second moment $\sum_{y \in \mathbb{F}_2^I} S_I(y)^2 = |I| \cdot 2^{|I|}$ and fourth-moment upper bound $\sum_{y \in \mathbb{F}_2^I} S_I(y)^4 \le 3 |I|^2 \cdot 2^{|I|}$ of the Rademacher sum $S_I(y) = \sum_{i \in I} (-1)^{y_i}$ by `Finset` induction, and derives the square-root-free Khintchine/Paley–Zygmund $L^1$ lower bound $(|I|/3)\,(2^{|I|})^2 \le (\sum_y |S_I(y)|)^2$ via elementary finite-sum Lagrange identities.
- `Green89MajorityLowerBound/Basic.lean`: Expresses $\sum_{v \in V} |2\,\mathrm{wt}(v) - n|$ as the sum of coordinate correlations against the $\pm 1$ majority indicator, uses $\varepsilon$-stability across coordinate hyperplanes to prove $\sum_{v \in V} |2\,\mathrm{wt}(v) - n| \le (k + 2n\varepsilon)|V|$, applies the reverse triangle inequality outside $I$ to deduce $(n - k)/3 \le (2k + 2n\varepsilon)^2$, and specializes to $c = 1/100$, odd square $n = (2m + 1)^2$, and $\varepsilon = \frac{1}{10(2m + 1)} \in (0, \delta)$.
- `Challenge.lean` / `Solution.lean`: Statement of record matching upstream definitions verbatim, and its unconditional proof from `Green89MajorityLowerBound`.

## References

- **[Gr26]** Ben Green, *100 Open Problems*, Problem 89, <https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.89>.
- **[GS16]** Ben Green and Tom Sanders, *Fourier uniformity on subspaces*, <https://arxiv.org/abs/1510.08739>.
- **[CF13]** David Conlon and Jacob Fox, *Graph removal lemmas*, <https://arxiv.org/abs/1211.3487>, Lemma 3.6.
- **[IW23]** Siddharth Iyer and Michael Whitmeyer, *Searching for Regularity in Bounded Functions*, <https://arxiv.org/abs/2207.13312>, Lemma 4.11.

## Check locally

```bash
palomar-kit check --full
```
