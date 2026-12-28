module

public import Green89MajorityLowerBound.CoordEquiv
public import Green89MajorityLowerBound.Moments
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Linear Codimension Lower Bound for Subspace Stability of Strict Majority

This module proves [IW23, Lemma 4.11] in the formulation of `Green89.green_89.variants.majority_lower_bound`:
for `c = 1 / 100` and every `δ > 0`, choosing an odd square dimension `n = (2m + 1)^2` and
`ε = 1 / (10 * (2m + 1)) ∈ (0, δ)` forces every `ε`-codimension-1-stable linear subspace
`V ≤ (Fin n → ZMod 2)` for the strict majority set to satisfy
`c / ε ≤ n - Module.finrank (ZMod 2) V`.
-/

namespace Green89MajorityLowerBound.Internal

/-- The strict majority set `{x ∈ 𝔽₂^n | n < 2 * wt(x)}`. -/
def majSet (n : ℕ) : Set (Fin n → ZMod 2) :=
  {x | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card}

/-- Proportion of points of `V` lying in `A`. -/
noncomputable def subspaceDensity' {n : ℕ} (A : Set (Fin n → ZMod 2))
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  ((V : Set (Fin n → ZMod 2)) ∩ A).ncard / ((V : Set (Fin n → ZMod 2)).ncard : ℝ)

/-- Hamming weight `# {i | x i = 1}`. -/
def hammingWt {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = 1).card

open Classical in
/-- `±1` indicator of the strict majority set `majSet n`. -/
noncomputable def majSign (n : ℕ) (x : Fin n → ZMod 2) : ℝ :=
  if x ∈ majSet n then 1 else -1

lemma bSign_eq_one_sub_two_ite (a : ZMod 2) :
    bSign a = 1 - 2 * (if a = 1 then (1 : ℝ) else 0) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [bSign_zero, ite_eq_right (by decide : (0 : ZMod 2) ≠ 1)]
    ring
  · rw [bSign_one, ite_eq_left rfl]
    ring

lemma sum_bSign_eq_sub_two_wt {n : ℕ} (x : Fin n → ZMod 2) :
    (∑ i : Fin n, bSign (x i)) = (n : ℝ) - 2 * (hammingWt x : ℝ) := by
  unfold hammingWt
  simp_rw [bSign_eq_one_sub_two_ite]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

open Classical in
lemma neg_majSign_mul_sum_bSign {n : ℕ} (x : Fin n → ZMod 2) :
    -(majSign n x * (∑ i : Fin n, bSign (x i))) = |2 * (hammingWt x : ℝ) - (n : ℝ)| := by
  rw [sum_bSign_eq_sub_two_wt]
  by_cases h : n < 2 * hammingWt x
  · have hmem : x ∈ majSet n := h
    have hreal : (n : ℝ) < 2 * (hammingWt x : ℝ) := by exact_mod_cast h
    have hnonneg : 0 ≤ 2 * (hammingWt x : ℝ) - (n : ℝ) := by linarith
    rw [abs_of_nonneg hnonneg]
    unfold majSign
    rw [ite_eq_left hmem]
    ring
  · have hnotmem : x ∉ majSet n := h
    have hle : 2 * hammingWt x ≤ n := by omega
    have hreal : 2 * (hammingWt x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have hnonpos : 2 * (hammingWt x : ℝ) - (n : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    unfold majSign
    rw [ite_eq_right hnotmem]
    ring

open Classical in
private lemma sum_ite_mem_eq_ncard_inter {n : ℕ} (A : Set (Fin n → ZMod 2))
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∑ w : W, if w.1 ∈ A then (1 : ℝ) else 0) =
      (((W : Set (Fin n → ZMod 2)) ∩ A).ncard : ℝ) := by
  let e : {w : W // w.1 ∈ A} ≃ ↥((W : Set (Fin n → ZMod 2)) ∩ A) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter (fun w : W ↦ w.1 ∈ A)).card =
      ((W : Set (Fin n → ZMod 2)) ∩ A).ncard := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  have hsum : (∑ w : W, if w.1 ∈ A then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun w : W ↦ w.1 ∈ A)).card : ℝ) := by
    simp
  rw [hsum, hcard]

open Classical in
private lemma sum_ite_coord_zero_eq_ncard {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    (∑ v : V, if v.1 i = 0 then (1 : ℝ) else 0) =
      (((coordHyperplane V i : Submodule (ZMod 2) (Fin n → ZMod 2)) :
        Set (Fin n → ZMod 2)).ncard : ℝ) := by
  let e : {v : V // v.1 i = 0} ≃ coordHyperplane V i :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter (fun v : V ↦ v.1 i = 0)).card =
      ((coordHyperplane V i : Set (Fin n → ZMod 2))).ncard := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  have hsum : (∑ v : V, if v.1 i = 0 then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun v : V ↦ v.1 i = 0)).card : ℝ) := by
    simp
  rw [hsum, hcard]

open Classical in
private lemma sum_ite_mem_and_coord_zero_eq_ncard {n : ℕ} (A : Set (Fin n → ZMod 2))
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    (∑ v : V, if (v.1 ∈ A ∧ v.1 i = 0) then (1 : ℝ) else 0) =
      ((((coordHyperplane V i : Submodule (ZMod 2) (Fin n → ZMod 2)) :
        Set (Fin n → ZMod 2)) ∩ A).ncard : ℝ) := by
  let e : {v : V // v.1 ∈ A ∧ v.1 i = 0} ≃
      ↥(((coordHyperplane V i : Set (Fin n → ZMod 2))) ∩ A) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨⟨x.1.2, x.2.2⟩, x.2.1⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1.1⟩, ⟨y.2.2, y.2.1.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter (fun v : V ↦ v.1 ∈ A ∧ v.1 i = 0)).card =
      (((coordHyperplane V i : Set (Fin n → ZMod 2))) ∩ A).ncard := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  have hsum : (∑ v : V, if (v.1 ∈ A ∧ v.1 i = 0) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun v : V ↦ v.1 ∈ A ∧ v.1 i = 0)).card : ℝ) := by
    simp
  rw [hsum, hcard]

open Classical in
private lemma majSign_mul_bSign (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    majSign n x * bSign (x i) =
      4 * (if (x ∈ majSet n ∧ x i = 0) then (1 : ℝ) else 0) -
      2 * (if x ∈ majSet n then (1 : ℝ) else 0) -
      2 * (if x i = 0 then (1 : ℝ) else 0) + 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  unfold majSign
  by_cases hA : x ∈ majSet n <;> rcases zmod2_eq_zero_or_one (x i) with hi | hi
  · rw [hi, bSign_zero, ite_eq_left hA, ite_eq_left ⟨hA, rfl⟩, ite_eq_left hA, ite_eq_left rfl]
    norm_num
  · rw [hi, bSign_one, ite_eq_left hA, ite_eq_right (fun h ↦ h10 h.2), ite_eq_left hA, ite_eq_right h10]
    norm_num
  · rw [hi, bSign_zero, ite_eq_right hA, ite_eq_right (fun h ↦ hA h.1), ite_eq_right hA, ite_eq_left rfl]
    norm_num
  · rw [hi, bSign_one, ite_eq_right hA, ite_eq_right (fun h ↦ hA h.1), ite_eq_right hA, ite_eq_right h10]
    norm_num

open Classical in
/-- Correlation of `majSign` with a single coordinate `bSign (v i)` on a `ε`-stable subspace `V`. -/
private lemma coord_corr_upper_bound {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hstab : ∀ W ≤ V, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V →
      |subspaceDensity' (majSet n) V - subspaceDensity' (majSet n) W| ≤ ε)
    (i : Fin n) :
    -(∑ v : V, majSign n v.1 * bSign (v.1 i)) ≤
      ((if ∀ v : V, v.1 i = 0 then (1 : ℝ) else 0) + 2 * ε) * (Fintype.card V : ℝ) := by
  have hNV_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
  by_cases hzero : ∀ v : V, v.1 i = 0
  · rw [ite_eq_left hzero]
    have hpt : ∀ v : V, -(majSign n v.1 * bSign (v.1 i)) ≤ 1 := by
      intro v
      rw [hzero v, bSign_zero, mul_one]
      unfold majSign
      split_ifs <;> norm_num
    have hsum_le :
        -(∑ v : V, majSign n v.1 * bSign (v.1 i)) ≤ (Fintype.card V : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      calc
        (∑ v : V, -(majSign n v.1 * bSign (v.1 i))) ≤ ∑ _ : V, (1 : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ hpt v
        _ = (Fintype.card V : ℝ) := by simp
    have hextra : 0 ≤ 2 * ε * (Fintype.card V : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hε) hNV_nonneg
    linarith
  · rw [ite_eq_right hzero, zero_add]
    have hex : ∃ v₀ : V, v₀.1 i ≠ 0 := by
      by_contra h
      apply hzero
      intro v
      by_contra hv
      exact h ⟨v, hv⟩
    rcases hex with ⟨v₀, hv₀_ne⟩
    have hv₀ : v₀.1 i = 1 := (zmod2_ne_zero_iff (v₀.1 i)).mp hv₀_ne
    let W := coordHyperplane V i
    have hdim : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V :=
      finrank_coordHyperplane_add_one V i v₀ hv₀
    have hW_stab : |subspaceDensity' (majSet n) V - subspaceDensity' (majSet n) W| ≤ ε :=
      hstab W (coordHyperplane_le V i) hdim
    have hW_ncard : ((W : Set (Fin n → ZMod 2)).ncard : ℝ) =
        (2 : ℝ) ^ Module.finrank (ZMod 2) W := by
      rw [ncard_subspace W]
      push_cast
      rfl
    have hV_ncard : ((V : Set (Fin n → ZMod 2)).ncard : ℝ) =
        2 * ((W : Set (Fin n → ZMod 2)).ncard : ℝ) := by
      rw [ncard_subspace V, ← hdim, pow_succ, hW_ncard]
      push_cast
      ring
    have hV_fcard : (Fintype.card V : ℝ) = ((V : Set (Fin n → ZMod 2)).ncard : ℝ) := by
      rw [fintypeCard_subspace V, ncard_subspace V]
    have hW_pos : (0 : ℝ) < ((W : Set (Fin n → ZMod 2)).ncard : ℝ) := by
      rw [hW_ncard]
      positivity
    have hV_pos : (0 : ℝ) < ((V : Set (Fin n → ZMod 2)).ncard : ℝ) := by
      linarith
    have hW_num :
        (((W : Set (Fin n → ZMod 2)) ∩ majSet n).ncard : ℝ) =
          subspaceDensity' (majSet n) W * ((W : Set (Fin n → ZMod 2)).ncard : ℝ) :=
      (div_eq_iff hW_pos.ne').mp rfl
    have hV_num :
        (((V : Set (Fin n → ZMod 2)) ∩ majSet n).ncard : ℝ) =
          subspaceDensity' (majSet n) V * ((V : Set (Fin n → ZMod 2)).ncard : ℝ) :=
      (div_eq_iff hV_pos.ne').mp rfl
    have hsum_eq :
        -(∑ v : V, majSign n v.1 * bSign (v.1 i)) =
          2 * (subspaceDensity' (majSet n) V - subspaceDensity' (majSet n) W) *
            (Fintype.card V : ℝ) := by
      simp_rw [majSign_mul_bSign]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_ite_mem_and_coord_zero_eq_ncard, sum_ite_mem_eq_ncard_inter,
        sum_ite_coord_zero_eq_ncard]
      have h1 : (∑ _ : V, (1 : ℝ)) = (Fintype.card V : ℝ) := by simp
      rw [h1, hV_fcard, hW_num, hV_num, hV_ncard]
      ring
    rw [hsum_eq]
    have hle_abs :
        subspaceDensity' (majSet n) V - subspaceDensity' (majSet n) W ≤
          |subspaceDensity' (majSet n) V - subspaceDensity' (majSet n) W| :=
      le_abs_self _
    have hdiff_le : subspaceDensity' (majSet n) V - subspaceDensity' (majSet n) W ≤ ε :=
      hle_abs.trans hW_stab
    exact mul_le_mul_of_nonneg_right (by linarith) hNV_nonneg

open Classical in
/-- Stability upper bound on the sum of `|2 * wt(v) - n|` over `v : V`. -/
theorem sum_abs_weight_le_of_stable {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hstab : ∀ W ≤ V, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V →
      |subspaceDensity' (majSet n) V - subspaceDensity' (majSet n) W| ≤ ε) :
    (∑ v : V, |2 * (hammingWt v.1 : ℝ) - (n : ℝ)|) ≤
      (((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) + 2 * (n : ℝ) * ε) * (Fintype.card V : ℝ) := by
  have hlhs :
      (∑ v : V, |2 * (hammingWt v.1 : ℝ) - (n : ℝ)|) =
        ∑ i : Fin n, -(∑ v : V, majSign n v.1 * bSign (v.1 i)) := by
    simp_rw [← neg_majSign_mul_sum_bSign, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_comm
  rw [hlhs]
  have hsum_le :
      (∑ i : Fin n, -(∑ v : V, majSign n v.1 * bSign (v.1 i))) ≤
        ∑ i : Fin n,
          (((if ∀ v : V, v.1 i = 0 then (1 : ℝ) else 0) + 2 * ε) * (Fintype.card V : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ coord_corr_upper_bound V hε hstab i
  refine hsum_le.trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  have hZ :
      (∑ i : Fin n, if ∀ v : V, v.1 i = 0 then (1 : ℝ) else 0) ≤
        ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
    have hs : (∑ i : Fin n, if ∀ v : V, v.1 i = 0 then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun i : Fin n ↦ ∀ v : V, v.1 i = 0)).card : ℝ) := by
      simp
    rw [hs]
    exact_mod_cast card_zero_coords_le_codim V
  have h2ε : (∑ _ : Fin n, 2 * ε) = 2 * (n : ℝ) * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h2ε]
  have hNV_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hNV_nonneg

open Classical in
/-- Reverse-triangle lower bound relating `∑ y, |radSum I y|` to `∑ v : V, |2 * wt(v) - n|`. -/
theorem sum_abs_radSum_le_sum_abs_weight_add_codim {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (I : Finset (Fin n))
    (hbij : Function.Bijective (restrictTo V I)) :
    (∑ y : (↥I → ZMod 2), |radSum I y|) ≤
      (∑ v : V, |2 * (hammingWt v.1 : ℝ) - (n : ℝ)|) +
        ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
  let e : V ≃ (↥I → ZMod 2) := Equiv.ofBijective (restrictTo V I) hbij
  rw [← Equiv.sum_comp e (fun y ↦ |radSum I y|)]
  let J : Finset (Fin n) := Finset.univ.filter (fun i ↦ i ∉ I)
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro i hiI hiJ
    exact (Finset.mem_filter.mp hiJ).2 hiI
  have hunion : I ∪ J = Finset.univ := by
    ext i
    constructor
    · intro _
      exact Finset.mem_univ i
    · intro _
      by_cases hi : i ∈ I
      · exact Finset.mem_union_left J hi
      · exact Finset.mem_union_right I (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hJ_card : J.card = n - Module.finrank (ZMod 2) V := by
    have hc : (I ∪ J).card = I.card + J.card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin,
      card_eq_finrank_of_bijective V I hbij] at hc
    omega
  have hpt : ∀ v : V,
      |radSum I (e v)| ≤ |2 * (hammingWt v.1 : ℝ) - (n : ℝ)| +
        ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
    intro v
    let f : Fin n → ℝ := fun i ↦ bSign (v.1 i)
    have hrad : radSum I (e v) = ∑ i ∈ I, bSign (v.1 i) := by
      unfold radSum
      have hatt : (∑ k ∈ I.attach, f k.1) = ∑ i ∈ I, f i := by
        rw [Finset.sum_attach]
      exact hatt
    have hfull : (∑ i : Fin n, bSign (v.1 i)) =
        (∑ i ∈ I, bSign (v.1 i)) + (∑ i ∈ J, bSign (v.1 i)) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hJ_bound : |∑ i ∈ J, bSign (v.1 i)| ≤ ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
      calc
        |∑ i ∈ J, bSign (v.1 i)| ≤ ∑ i ∈ J, |bSign (v.1 i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _ ∈ J, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_bSign (v.1 i)
        _ = (J.card : ℝ) := by simp
        _ = ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by rw [hJ_card]
    have heq_sub :
        radSum I (e v) = (∑ i : Fin n, bSign (v.1 i)) + (-(∑ i ∈ J, bSign (v.1 i))) := by
      rw [hrad, hfull]
      ring
    have habs_full : |∑ i : Fin n, bSign (v.1 i)| = |2 * (hammingWt v.1 : ℝ) - (n : ℝ)| := by
      rw [sum_bSign_eq_sub_two_wt, abs_sub_comm]
    calc
      |radSum I (e v)|
        = |(∑ i : Fin n, bSign (v.1 i)) + (-(∑ i ∈ J, bSign (v.1 i)))| := by rw [heq_sub]
      _ ≤ |∑ i : Fin n, bSign (v.1 i)| + |-(∑ i ∈ J, bSign (v.1 i))| := abs_add_le _ _
      _ = |2 * (hammingWt v.1 : ℝ) - (n : ℝ)| + |∑ i ∈ J, bSign (v.1 i)| := by
          rw [habs_full, abs_neg]
      _ ≤ |2 * (hammingWt v.1 : ℝ) - (n : ℝ)| + ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
          linarith
  calc
    (∑ v : V, |radSum I (e v)|) ≤
      ∑ v : V, (|2 * (hammingWt v.1 : ℝ) - (n : ℝ)| +
        ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ hpt v
    _ = (∑ v : V, |2 * (hammingWt v.1 : ℝ) - (n : ℝ)|) +
        ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

open Classical in
/-- Main internal theorem proving `Green89.green_89.variants.majority_lower_bound`. -/
theorem majority_lower_bound_main :
    ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ n : ℕ, Odd n ∧
      ∀ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        (∀ W ≤ V, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V →
          |subspaceDensity' (majSet n) V - subspaceDensity' (majSet n) W| ≤ ε) →
          c / ε ≤ ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
  let c : ℝ := (1 : ℝ) / 100
  refine ⟨c, by norm_num, ?_⟩
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (10 * δ))
  let s : ℕ := 2 * m + 1
  have hs_ge_one : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have h10s_pos : (0 : ℝ) < 10 * (s : ℝ) := mul_pos (by norm_num) hs_pos
  let ε : ℝ := 1 / (10 * (s : ℝ))
  have hε_pos : 0 < ε := one_div_pos.mpr h10s_pos
  have hε_mul : ε * (10 * (s : ℝ)) = 1 := one_div_mul_cancel h10s_pos.ne'
  have hε_lt_δ : ε < δ := by
    have h10δ_pos : 0 < 10 * δ := mul_pos (by norm_num) hδ
    have hms : (m : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : m < s)
    have h1 : 1 < (s : ℝ) * (10 * δ) := by
      have hmul : (1 / (10 * δ)) * (10 * δ) < (s : ℝ) * (10 * δ) :=
        mul_lt_mul_of_pos_right (hm.trans hms) h10δ_pos
      have hcancel : (1 / (10 * δ)) * (10 * δ) = 1 := one_div_mul_cancel h10δ_pos.ne'
      linarith
    have h2 : ε * (10 * (s : ℝ)) < δ * (10 * (s : ℝ)) := by linarith
    by_contra hnot
    have hle : δ ≤ ε := le_of_not_gt hnot
    have hmul_le : δ * (10 * (s : ℝ)) ≤ ε * (10 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_right hle h10s_pos.le
    linarith
  let n : ℕ := s * s
  have hn_odd : Odd n := ⟨2 * m * m + 2 * m, by dsimp only [n, s]; ring⟩
  refine ⟨ε, ⟨hε_pos, hε_lt_δ⟩, n, hn_odd, ?_⟩
  intro V hstab
  rcases exists_bijective_restrictTo V with ⟨I, hbij⟩
  let d : ℕ := Module.finrank (ZMod 2) V
  let k : ℕ := n - d
  have hd_eq : I.card = d := card_eq_finrank_of_bijective V I hbij
  have hd_le_n : d ≤ n := finrank_subspace_le V
  have hdk : (d : ℝ) + (k : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : d + k = n)
  have hn_eq : (n : ℝ) = (s : ℝ) ^ 2 := by
    dsimp only [n]
    push_cast
    ring
  let NV : ℝ := (Fintype.card V : ℝ)
  have hNV_eq : NV = (2 : ℝ) ^ I.card := by
    dsimp only [NV]
    rw [fintypeCard_subspace V, ← card_eq_finrank_of_bijective V I hbij]
    push_cast
    rfl
  have hNV_pos : 0 < NV := by
    rw [hNV_eq]
    positivity
  have hup1 :
      (∑ v : V, |2 * (hammingWt v.1 : ℝ) - (n : ℝ)|) ≤
        ((k : ℝ) + 2 * (n : ℝ) * ε) * NV :=
    sum_abs_weight_le_of_stable V hε_pos.le hstab
  have hup2 :
      (∑ y : (↥I → ZMod 2), |radSum I y|) ≤
        (∑ v : V, |2 * (hammingWt v.1 : ℝ) - (n : ℝ)|) + (k : ℝ) * NV :=
    sum_abs_radSum_le_sum_abs_weight_add_codim V I hbij
  have hrad_upper :
      (∑ y : (↥I → ZMod 2), |radSum I y|) ≤ (2 * (k : ℝ) + 2 * (n : ℝ) * ε) * NV := by
    linarith
  have hrad_nonneg : 0 ≤ ∑ y : (↥I → ZMod 2), |radSum I y| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrad_sq_upper :
      (∑ y : (↥I → ZMod 2), |radSum I y|) ^ 2 ≤
        ((2 * (k : ℝ) + 2 * (n : ℝ) * ε) * NV) ^ 2 := by
    have hdiff :
        0 ≤ ((2 * (k : ℝ) + 2 * (n : ℝ) * ε) * NV - ∑ y : (↥I → ZMod 2), |radSum I y|) *
          ((2 * (k : ℝ) + 2 * (n : ℝ) * ε) * NV + ∑ y : (↥I → ZMod 2), |radSum I y|) :=
      mul_nonneg (by linarith) (by linarith)
    have hid :
        ((2 * (k : ℝ) + 2 * (n : ℝ) * ε) * NV - ∑ y : (↥I → ZMod 2), |radSum I y|) *
          ((2 * (k : ℝ) + 2 * (n : ℝ) * ε) * NV + ∑ y : (↥I → ZMod 2), |radSum I y|) =
        ((2 * (k : ℝ) + 2 * (n : ℝ) * ε) * NV) ^ 2 -
          (∑ y : (↥I → ZMod 2), |radSum I y|) ^ 2 := by ring
    linarith
  have hrad_sq_lower :
      ((d : ℝ) / 3) * NV ^ 2 ≤ (∑ y : (↥I → ZMod 2), |radSum I y|) ^ 2 := by
    rw [← hd_eq, hNV_eq]
    exact radSum_l1_sq_lower_bound I
  have hmain_ineq : (d : ℝ) / 3 ≤ (2 * (k : ℝ) + 2 * (n : ℝ) * ε) ^ 2 := by
    have hNV2_pos : 0 < NV ^ 2 := pow_pos hNV_pos 2
    have hmul :
        NV ^ 2 * ((d : ℝ) / 3) ≤ NV ^ 2 * (2 * (k : ℝ) + 2 * (n : ℝ) * ε) ^ 2 := by
      calc
        NV ^ 2 * ((d : ℝ) / 3) = ((d : ℝ) / 3) * NV ^ 2 := by ring
        _ ≤ ((2 * (k : ℝ) + 2 * (n : ℝ) * ε) * NV) ^ 2 := hrad_sq_lower.trans hrad_sq_upper
        _ = NV ^ 2 * (2 * (k : ℝ) + 2 * (n : ℝ) * ε) ^ 2 := by ring
    by_contra hnot
    have hlt : (2 * (k : ℝ) + 2 * (n : ℝ) * ε) ^ 2 < (d : ℝ) / 3 := lt_of_not_ge hnot
    have hmul_lt :
        NV ^ 2 * (2 * (k : ℝ) + 2 * (n : ℝ) * ε) ^ 2 < NV ^ 2 * ((d : ℝ) / 3) :=
      mul_lt_mul_of_pos_left hlt hNV2_pos
    linarith
  have hc_div_ε : c / ε = (s : ℝ) / 10 := by
    apply (div_eq_iff hε_pos.ne').mpr
    dsimp only [c]
    calc
      (1 : ℝ) / 100 = ((1 : ℝ) / 100) * (ε * (10 * (s : ℝ))) := by
        rw [hε_mul, mul_one]
      _ = (s : ℝ) / 10 * ε := by ring
  have h2nε : 2 * (n : ℝ) * ε = (s : ℝ) / 5 := by
    rw [hn_eq]
    calc
      2 * (s : ℝ) ^ 2 * ε = ((s : ℝ) / 5) * (ε * (10 * (s : ℝ))) := by ring
      _ = (s : ℝ) / 5 := by rw [hε_mul, mul_one]
  rw [hc_div_ε]
  change (s : ℝ) / 10 ≤ (k : ℝ)
  by_contra hk_not_le
  have hk_lt : (k : ℝ) < (s : ℝ) / 10 := lt_of_not_ge hk_not_le
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hs_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_one
  have hs_le_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by
    have hdiff : 0 ≤ (s : ℝ) * ((s : ℝ) - 1) := mul_nonneg hs_pos.le (by linarith)
    linarith [show (s : ℝ) * ((s : ℝ) - 1) = (s : ℝ) ^ 2 - (s : ℝ) by ring]
  have hd_lower : (3 / 10 : ℝ) * (s : ℝ) ^ 2 ≤ (d : ℝ) / 3 := by
    linarith
  have hrhs_lt : (2 * (k : ℝ) + 2 * (n : ℝ) * ε) ^ 2 < (4 / 25 : ℝ) * (s : ℝ) ^ 2 := by
    rw [h2nε]
    have ha_nonneg : 0 ≤ 2 * (k : ℝ) + (s : ℝ) / 5 := by linarith
    have ha_lt : 2 * (k : ℝ) + (s : ℝ) / 5 < (2 / 5 : ℝ) * (s : ℝ) := by linarith
    have hprod :
        0 < ((2 / 5 : ℝ) * (s : ℝ) - (2 * (k : ℝ) + (s : ℝ) / 5)) *
          ((2 / 5 : ℝ) * (s : ℝ) + (2 * (k : ℝ) + (s : ℝ) / 5)) :=
      mul_pos (by linarith) (by linarith)
    have hid :
        ((2 / 5 : ℝ) * (s : ℝ) - (2 * (k : ℝ) + (s : ℝ) / 5)) *
          ((2 / 5 : ℝ) * (s : ℝ) + (2 * (k : ℝ) + (s : ℝ) / 5)) =
        (4 / 25 : ℝ) * (s : ℝ) ^ 2 - (2 * (k : ℝ) + (s : ℝ) / 5) ^ 2 := by ring
    linarith
  have hs2_pos : 0 < (s : ℝ) ^ 2 := pow_pos hs_pos 2
  linarith

end Green89MajorityLowerBound.Internal
