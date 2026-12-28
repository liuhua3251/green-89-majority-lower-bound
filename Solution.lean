module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Green89MajorityLowerBound

@[expose] public section

/-!
# Ben Green's Open Problem 89 (solution)

Extracted from `Upstream.lean` (`GreensOpenProblems/89.lean`) and proved unconditionally from
`Green89MajorityLowerBound`.

*References:*
- [Gr26] Ben Green, [100 Open Problems, Problem 89](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.89).
- [GS16] Ben Green and Tom Sanders, [Fourier uniformity on subspaces](https://arxiv.org/abs/1510.08739).
- [CF13] David Conlon and Jacob Fox, [Graph removal lemmas](https://arxiv.org/abs/1211.3487),
  Lemma 3.6.
- [IW23] Siddharth Iyer and Michael Whitmeyer,
  [Searching for Regularity in Bounded Functions](https://arxiv.org/abs/2207.13312), Lemma 4.11.
-/

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- `𝔽₂ n` is the vector space $\mathbb{F}_2^n$. -/
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

namespace Green89

variable {n : ℕ}

/-- The proportion of the points of the linear subspace $V$ that lie in $A$. -/
noncomputable def subspaceDensity (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) : ℝ :=
  ((V : Set (𝔽₂ n)) ∩ A).ncard / ((V : Set (𝔽₂ n)).ncard : ℝ)

/-- Restricting to any hyperplane of $V$ changes the density by at most $\varepsilon$. -/
def IsCodimOneStable (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) (ε : ℝ) : Prop :=
  ∀ W ≤ V, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V →
    |subspaceDensity A V - subspaceDensity A W| ≤ ε

/-- For arbitrarily small $\varepsilon$, the strict majority set in an odd-dimensional
binary cube forces every stable linear subspace to have codimension at least $c/\varepsilon$.
This follows from [IW23, Lemma 4.11] for affine restrictions of the majority function. -/
theorem green_89.variants.majority_lower_bound :
    ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ n : ℕ, Odd n ∧
      ∀ V : Submodule (ZMod 2) (𝔽₂ n),
        IsCodimOneStable {x | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card} V ε →
          c / ε ≤ ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
  exact Green89MajorityLowerBound.Internal.majority_lower_bound_main

end Green89
