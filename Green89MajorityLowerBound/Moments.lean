module

public import Green89MajorityLowerBound.CoordEquiv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rademacher Moments and Polynomial $L^1$ Lower Bound over `(I → ZMod 2)`

This module computes the second moment and fourth-moment upper bound of the Rademacher sum
`radSum I y = ∑ k ∈ I.attach, bSign (y k)` over `y : ↥I → ZMod 2` by induction on `I`,
and derives the square-root-free $L^1$ lower bound
`((I.card : ℝ) / 3) * ((2 : ℝ) ^ I.card) ^ 2 ≤ (∑ y : (↥I → ZMod 2), |radSum I y|) ^ 2`.
-/

namespace Green89MajorityLowerBound.Internal

/-- Rademacher sign on `ZMod 2`: `0 ↦ 1`, `1 ↦ -1`. -/
def bSign (a : ZMod 2) : ℝ :=
  if a = 1 then -1 else 1

lemma bSign_zero : bSign 0 = 1 := by
  unfold bSign
  exact ite_eq_right (by decide : (0 : ZMod 2) ≠ 1)

lemma bSign_one : bSign 1 = -1 := by
  unfold bSign
  exact ite_eq_left rfl

lemma abs_bSign (a : ZMod 2) : |bSign a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · rw [bSign_zero]; norm_num
  · rw [bSign_one]; norm_num

lemma sum_zmod2 (f : ZMod 2 → ℝ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2))),
    Finset.sum_singleton]

/-- Rademacher sum over a coordinate subset `J : Finset (Fin n)`. -/
def radSum {n : ℕ} (J : Finset (Fin n)) (y : ↥J → ZMod 2) : ℝ :=
  ∑ k ∈ J.attach, bSign (y k)

/-- Splitting `(↥(insert a I) → ZMod 2)` into `(↥I → ZMod 2) × ZMod 2` for `a ∉ I`. -/
def piInsertEquiv {n : ℕ} {I : Finset (Fin n)} {a : Fin n} (ha : a ∉ I) :
    (↥(insert a I) → ZMod 2) ≃ ((↥I → ZMod 2) × ZMod 2) where
  toFun y :=
    (fun i ↦ y ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
     y ⟨a, Finset.mem_insert_self a I⟩)
  invFun p k :=
    if h : k.1 = a then p.2
    else p.1 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩
  left_inv y := by
    funext k
    dsimp only
    by_cases h : k.1 = a
    · rw [dite_eq_left h]
      exact congrArg y (Subtype.ext h.symm)
    · rw [dite_eq_right h]
  right_inv := by
    rintro ⟨x, b⟩
    apply Prod.ext
    · funext i
      have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
      dsimp only
      rw [dite_eq_right hne]
    · dsimp only
      rw [dite_eq_left rfl]

lemma radSum_piInsertEquiv_symm {n : ℕ} {I : Finset (Fin n)} {a : Fin n} (ha : a ∉ I)
    (x : ↥I → ZMod 2) (b : ZMod 2) :
    radSum (insert a I) ((piInsertEquiv ha).symm (x, b)) = radSum I x + bSign b := by
  let g : Fin n → ℝ := fun k ↦ if hk : k ∈ I then bSign (x ⟨k, hk⟩) else bSign b
  have hterm : ∀ k ∈ (insert a I).attach,
      bSign ((piInsertEquiv ha).symm (x, b) k) = g k.1 := by
    rintro ⟨k, hk⟩ _
    change bSign (if h : k = a then b else x ⟨k, (Finset.mem_insert.mp hk).resolve_left h⟩) =
      if hkI : k ∈ I then bSign (x ⟨k, hkI⟩) else bSign b
    by_cases h : k = a
    · have hk_not_I : k ∉ I := h ▸ ha
      rw [dite_eq_left h, dite_eq_right hk_not_I]
    · have hkI : k ∈ I := (Finset.mem_insert.mp hk).resolve_left h
      rw [dite_eq_right h, dite_eq_left hkI]
  unfold radSum
  rw [Finset.sum_congr rfl hterm]
  have hatt1 : (∑ k ∈ (insert a I).attach, g k.1) = ∑ k ∈ insert a I, g k := by
    rw [Finset.sum_attach]
  rw [hatt1, Finset.sum_insert ha]
  have hga : g a = bSign b := dite_eq_right ha
  have hatt2 : (∑ k ∈ I.attach, g k.1) = ∑ k ∈ I, g k := by
    rw [Finset.sum_attach]
  have hgI : (∑ k ∈ I, g k) = ∑ k ∈ I.attach, bSign (x k) := by
    rw [← hatt2]
    refine Finset.sum_congr rfl ?_
    rintro ⟨k, hkI⟩ _
    exact dite_eq_left hkI
  rw [hga, hgI, add_comm]

lemma sum_radSum_insert {n : ℕ} {I : Finset (Fin n)} {a : Fin n} (ha : a ∉ I)
    (Φ : ℝ → ℝ) :
    (∑ y : (↥(insert a I) → ZMod 2), Φ (radSum (insert a I) y)) =
      ∑ x : (↥I → ZMod 2), (Φ (radSum I x + 1) + Φ (radSum I x - 1)) := by
  rw [← Equiv.sum_comp (piInsertEquiv ha).symm (fun y ↦ Φ (radSum (insert a I) y)),
    Fintype.sum_prod_type (fun p ↦ Φ (radSum (insert a I) ((piInsertEquiv ha).symm p)))]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [sum_zmod2, radSum_piInsertEquiv_symm ha x 0, radSum_piInsertEquiv_symm ha x 1,
    bSign_zero, bSign_one]
  have hsub : radSum I x + (-1 : ℝ) = radSum I x - 1 := by ring
  rw [hsub]

/-- Exact second moment of `radSum I` over `↥I → ZMod 2`. -/
theorem sum_radSum_sq {n : ℕ} (I : Finset (Fin n)) :
    (∑ y : (↥I → ZMod 2), radSum I y ^ 2) =
      (I.card : ℝ) * ((2 : ℝ) ^ I.card) := by
  refine Finset.induction_on I ?_ ?_
  · simp [radSum]
  · intro a s ha ih
    rw [sum_radSum_insert ha (fun t ↦ t ^ 2)]
    have hsq : ∀ x : (↥s → ZMod 2),
        (radSum s x + 1) ^ 2 + (radSum s x - 1) ^ 2 = 2 * radSum s x ^ 2 + 2 :=
      fun _ ↦ by ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    have hconst : (∑ _ : (↥s → ZMod 2), (2 : ℝ)) = ((2 : ℝ) ^ s.card) * 2 := by
      rw [Finset.sum_const, Finset.card_univ, fintypeCard_pi_finset, nsmul_eq_mul]
      push_cast
      ring
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by exact_mod_cast hc
    have hpow : (2 : ℝ) ^ (insert a s).card = ((2 : ℝ) ^ s.card) * 2 := by
      rw [hc, pow_succ]
    rw [hconst, hcard, hpow]
    ring

/-- Fourth-moment upper bound `∑ y, (radSum I y)^4 ≤ 3 |I|^2 2^{|I|}`. -/
theorem sum_radSum_fourth_le {n : ℕ} (I : Finset (Fin n)) :
    (∑ y : (↥I → ZMod 2), radSum I y ^ 4) ≤
      3 * (I.card : ℝ) ^ 2 * ((2 : ℝ) ^ I.card) := by
  refine Finset.induction_on I ?_ ?_
  · simp [radSum]
  · intro a s ha ih
    rw [sum_radSum_insert ha (fun t ↦ t ^ 4)]
    have hfourth : ∀ x : (↥s → ZMod 2),
        (radSum s x + 1) ^ 4 + (radSum s x - 1) ^ 4 =
          2 * radSum s x ^ 4 + 12 * radSum s x ^ 2 + 2 :=
      fun _ ↦ by ring
    simp_rw [hfourth]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_radSum_sq s]
    have hconst : (∑ _ : (↥s → ZMod 2), (2 : ℝ)) = ((2 : ℝ) ^ s.card) * 2 := by
      rw [Finset.sum_const, Finset.card_univ, fintypeCard_pi_finset, nsmul_eq_mul]
      push_cast
      ring
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by exact_mod_cast hc
    have hpow : (2 : ℝ) ^ (insert a s).card = ((2 : ℝ) ^ s.card) * 2 := by
      rw [hc, pow_succ]
    rw [hconst, hcard, hpow]
    have hpos : (0 : ℝ) ≤ 4 * ((2 : ℝ) ^ s.card) := by positivity
    have hstep :
        2 * (3 * (s.card : ℝ) ^ 2 * (2 : ℝ) ^ s.card) +
          12 * ((s.card : ℝ) * (2 : ℝ) ^ s.card) + ((2 : ℝ) ^ s.card * 2) +
          4 * ((2 : ℝ) ^ s.card) =
        3 * ((s.card : ℝ) + 1) ^ 2 * (((2 : ℝ) ^ s.card) * 2) := by ring
    linarith

/-- Elementary finite-sum moment interpolation: for `u ≥ 0`, `(∑ u^2)^2 ≤ (∑ u)(∑ u^3)`. -/
private lemma sq_sum_sq_le_sum_mul_sum_cube {α : Type*} (s : Finset α) (u : α → ℝ)
    (hu : ∀ x ∈ s, 0 ≤ u x) :
    (∑ x ∈ s, u x ^ 2) ^ 2 ≤ (∑ x ∈ s, u x) * (∑ x ∈ s, u x ^ 3) := by
  have hnonneg :
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, u x * u y * (u x - u y) ^ 2 := by
    refine Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦ ?_
    exact mul_nonneg (mul_nonneg (hu x hx) (hu y hy)) (sq_nonneg _)
  have hexpand :
      (∑ x ∈ s, ∑ y ∈ s, u x * u y * (u x - u y) ^ 2) =
        2 * ((∑ x ∈ s, u x) * (∑ y ∈ s, u y ^ 3)) - 2 * (∑ x ∈ s, u x ^ 2) ^ 2 := by
    have hpt : ∀ x y : α,
        u x * u y * (u x - u y) ^ 2 =
          (u x ^ 3 * u y + u x * u y ^ 3) - 2 * (u x ^ 2 * u y ^ 2) :=
      fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- Elementary finite-sum Cauchy-Schwarz for cubes: `(∑ u^3)^2 ≤ (∑ u^2)(∑ u^4)`. -/
private lemma sq_sum_cube_le_sum_sq_mul_sum_fourth {α : Type*} (s : Finset α) (u : α → ℝ) :
    (∑ x ∈ s, u x ^ 3) ^ 2 ≤ (∑ x ∈ s, u x ^ 2) * (∑ x ∈ s, u x ^ 4) := by
  have hnonneg :
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, (u x * u y ^ 2 - u y * u x ^ 2) ^ 2 := by
    refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      (∑ x ∈ s, ∑ y ∈ s, (u x * u y ^ 2 - u y * u x ^ 2) ^ 2) =
        2 * ((∑ x ∈ s, u x ^ 2) * (∑ y ∈ s, u y ^ 4)) - 2 * (∑ x ∈ s, u x ^ 3) ^ 2 := by
    have hpt : ∀ x y : α,
        (u x * u y ^ 2 - u y * u x ^ 2) ^ 2 =
          (u x ^ 2 * u y ^ 4 + u x ^ 4 * u y ^ 2) - 2 * (u x ^ 3 * u y ^ 3) :=
      fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- Polynomial $L^1$ lower bound on Rademacher sums (Khintchine/Paley–Zygmund with constant `1/3`,
stated without square roots):
`((I.card : ℝ) / 3) * (2 ^ I.card)^2 ≤ (∑ y, |radSum I y|)^2`. -/
theorem radSum_l1_sq_lower_bound {n : ℕ} (I : Finset (Fin n)) :
    ((I.card : ℝ) / 3) * ((2 : ℝ) ^ I.card) ^ 2 ≤
      (∑ y : (↥I → ZMod 2), |radSum I y|) ^ 2 := by
  by_cases hI : I.card = 0
  · have hzero : ((I.card : ℝ) / 3) * ((2 : ℝ) ^ I.card) ^ 2 = 0 := by
      rw [hI]
      norm_num
    rw [hzero]
    exact sq_nonneg _
  · let u : (↥I → ZMod 2) → ℝ := fun y ↦ |radSum I y|
    let M1 : ℝ := ∑ y : (↥I → ZMod 2), u y
    let M2 : ℝ := ∑ y : (↥I → ZMod 2), u y ^ 2
    let M3 : ℝ := ∑ y : (↥I → ZMod 2), u y ^ 3
    let M4 : ℝ := ∑ y : (↥I → ZMod 2), u y ^ 4
    have hu_nonneg : ∀ y ∈ (Finset.univ : Finset (↥I → ZMod 2)), 0 ≤ u y :=
      fun _ _ ↦ abs_nonneg _
    have hM2_eq : M2 = (I.card : ℝ) * ((2 : ℝ) ^ I.card) := by
      dsimp only [M2, u]
      simp_rw [sq_abs]
      exact sum_radSum_sq I
    have hM4_le : M4 ≤ 3 * (I.card : ℝ) ^ 2 * ((2 : ℝ) ^ I.card) := by
      have h4 : ∀ y : (↥I → ZMod 2), u y ^ 4 = radSum I y ^ 4 := by
        intro y
        dsimp only [u]
        have hsq : |radSum I y| ^ 2 = radSum I y ^ 2 := sq_abs (radSum I y)
        calc
          |radSum I y| ^ 4 = (|radSum I y| ^ 2) ^ 2 := by ring
          _ = (radSum I y ^ 2) ^ 2 := by rw [hsq]
          _ = radSum I y ^ 4 := by ring
      dsimp only [M4]
      simp_rw [h4]
      exact sum_radSum_fourth_le I
    have hcs1 : M2 ^ 2 ≤ M1 * M3 :=
      sq_sum_sq_le_sum_mul_sum_cube Finset.univ u hu_nonneg
    have hcs2 : M3 ^ 2 ≤ M2 * M4 :=
      sq_sum_cube_le_sum_sq_mul_sum_fourth Finset.univ u
    have hM2_nonneg : 0 ≤ M2 := by
      rw [hM2_eq]
      positivity
    have hpow4 : M2 ^ 4 ≤ M1 ^ 2 * (M2 * M4) := by
      have hsq1 : (M2 ^ 2) ^ 2 ≤ (M1 * M3) ^ 2 := by
        have h0 : 0 ≤ M2 ^ 2 := sq_nonneg M2
        have hdiff : 0 ≤ (M1 * M3 - M2 ^ 2) * (M1 * M3 + M2 ^ 2) :=
          mul_nonneg (by linarith) (by linarith)
        have hid : (M1 * M3 - M2 ^ 2) * (M1 * M3 + M2 ^ 2) =
            (M1 * M3) ^ 2 - (M2 ^ 2) ^ 2 := by ring
        linarith
      have hmul2 : M1 ^ 2 * M3 ^ 2 ≤ M1 ^ 2 * (M2 * M4) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg M1)
      calc
        M2 ^ 4 = (M2 ^ 2) ^ 2 := by ring
        _ ≤ (M1 * M3) ^ 2 := hsq1
        _ = M1 ^ 2 * M3 ^ 2 := by ring
        _ ≤ M1 ^ 2 * (M2 * M4) := hmul2
    have hbound :
        M2 ^ 4 ≤ M1 ^ 2 * (M2 * (3 * (I.card : ℝ) ^ 2 * ((2 : ℝ) ^ I.card))) := by
      refine hpow4.trans ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hM4_le hM2_nonneg) (sq_nonneg M1)
    rw [hM2_eq] at hbound
    have hd_pos : (0 : ℝ) < (I.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hI
    have hfactor_pos :
        0 < 3 * (I.card : ℝ) ^ 3 * ((2 : ℝ) ^ I.card) ^ 2 :=
      mul_pos (mul_pos (by norm_num) (pow_pos hd_pos 3)) (by positivity)
    have hrewrite :
        (3 * (I.card : ℝ) ^ 3 * ((2 : ℝ) ^ I.card) ^ 2) *
          (((I.card : ℝ) / 3) * ((2 : ℝ) ^ I.card) ^ 2) ≤
        (3 * (I.card : ℝ) ^ 3 * ((2 : ℝ) ^ I.card) ^ 2) * M1 ^ 2 := by
      calc
        (3 * (I.card : ℝ) ^ 3 * ((2 : ℝ) ^ I.card) ^ 2) *
            (((I.card : ℝ) / 3) * ((2 : ℝ) ^ I.card) ^ 2)
          = ((I.card : ℝ) * (2 : ℝ) ^ I.card) ^ 4 := by ring
        _ ≤ M1 ^ 2 *
            (((I.card : ℝ) * (2 : ℝ) ^ I.card) *
              (3 * (I.card : ℝ) ^ 2 * (2 : ℝ) ^ I.card)) := hbound
        _ = (3 * (I.card : ℝ) ^ 3 * ((2 : ℝ) ^ I.card) ^ 2) * M1 ^ 2 := by ring
    by_contra hnot
    have hlt : M1 ^ 2 < ((I.card : ℝ) / 3) * ((2 : ℝ) ^ I.card) ^ 2 := lt_of_not_ge hnot
    have hmul_lt :
        (3 * (I.card : ℝ) ^ 3 * ((2 : ℝ) ^ I.card) ^ 2) * M1 ^ 2 <
          (3 * (I.card : ℝ) ^ 3 * ((2 : ℝ) ^ I.card) ^ 2) *
            (((I.card : ℝ) / 3) * ((2 : ℝ) ^ I.card) ^ 2) :=
      mul_lt_mul_of_pos_left hlt hfactor_pos
    linarith

end Green89MajorityLowerBound.Internal
