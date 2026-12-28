module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coordinate Projection Equivalences and Subspace Dimension over `ZMod 2`

This module establishes the linear-algebraic and cardinality infrastructure for subspaces
`V : Submodule (ZMod 2) (Fin n → ZMod 2)`:
1. Every subspace `V` admits an information set `I : Finset (Fin n)` of size `Module.finrank (ZMod 2) V`
   such that coordinate restriction `V → (I → ZMod 2)` is a bijection.
2. At most `n - Module.finrank (ZMod 2) V` coordinates vanish identically on `V`.
3. Every non-vanishing coordinate `i` cuts out a hyperplane `coordHyperplane V i ≤ V` of
   `finrank` one less and half the cardinality.
-/

namespace Green89MajorityLowerBound.Internal

lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

lemma zmod2_ne_zero_iff : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by
  decide

private lemma pow_two_injective : ∀ {a b : ℕ}, 2 ^ a = 2 ^ b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by rw [pow_zero, pow_succ] at h; omega
  | a + 1, 0, h => by rw [pow_succ, pow_zero] at h; omega
  | a + 1, b + 1, h => by
    rw [pow_succ, pow_succ] at h
    exact congrArg (· + 1) (pow_two_injective (by omega))

/-- Coordinate restriction of `V` onto a subset `I : Finset (Fin n)`. -/
def restrictTo {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (I : Finset (Fin n)) :
    V →ₗ[ZMod 2] (↥I → ZMod 2) where
  toFun v i := v.1 i.1
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma restrictTo_empty_surjective {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Function.Surjective (restrictTo V ∅) := by
  intro y
  refine ⟨0, ?_⟩
  funext ⟨a, ha⟩
  simp at ha

private lemma exists_bijective_restrictTo_aux {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∀ (fuel : ℕ) (I : Finset (Fin n)),
      n - I.card ≤ fuel →
      Function.Surjective (restrictTo V I) →
      ∃ J : Finset (Fin n), Function.Bijective (restrictTo V J)
  | 0, I, hfuel, hsurj => by
    by_cases hinj : Function.Injective (restrictTo V I)
    · exact ⟨I, hinj, hsurj⟩
    · exfalso
      have hex_pair : ∃ u w : V, restrictTo V I u = restrictTo V I w ∧ u ≠ w := by
        by_contra h
        apply hinj
        intro u w heq
        by_contra hne
        exact h ⟨u, w, heq, hne⟩
      rcases hex_pair with ⟨u, w, heq, hne⟩
      have hsub_ne : (u - w : V) ≠ 0 := sub_ne_zero.mpr hne
      have hval_ne : (u - w : V).1 ≠ 0 := fun h ↦ hsub_ne (Subtype.ext h)
      have hex : ∃ j : Fin n, (u - w : V).1 j ≠ 0 := by
        by_contra h
        apply hval_ne
        funext j
        by_contra hj
        exact h ⟨j, hj⟩
      rcases hex with ⟨j, hj_ne⟩
      have hj_not_mem : j ∉ I := by
        intro hjI
        have h1 : restrictTo V I u ⟨j, hjI⟩ = restrictTo V I w ⟨j, hjI⟩ :=
          congr_fun heq ⟨j, hjI⟩
        change u.1 j = w.1 j at h1
        have h0 : (u - w : V).1 j = 0 := sub_eq_zero.mpr h1
        exact hj_ne h0
      have hcard_ins : (insert j I).card = I.card + 1 := by simp [hj_not_mem]
      have hle_n : (insert j I).card ≤ n :=
        le_of_le_of_eq (Finset.card_le_univ (insert j I)) (Fintype.card_fin n)
      omega
  | fuel + 1, I, hfuel, hsurj => by
    by_cases hinj : Function.Injective (restrictTo V I)
    · exact ⟨I, hinj, hsurj⟩
    · have hex_pair : ∃ u w : V, restrictTo V I u = restrictTo V I w ∧ u ≠ w := by
        by_contra h
        apply hinj
        intro u w heq
        by_contra hne
        exact h ⟨u, w, heq, hne⟩
      rcases hex_pair with ⟨u, w, heq, hne⟩
      let v₀ : V := u - w
      have hsub_ne : v₀ ≠ 0 := sub_ne_zero.mpr hne
      have hval_ne : v₀.1 ≠ 0 := fun h ↦ hsub_ne (Subtype.ext h)
      have hex : ∃ j : Fin n, v₀.1 j ≠ 0 := by
        by_contra h
        apply hval_ne
        funext j
        by_contra hj
        exact h ⟨j, hj⟩
      rcases hex with ⟨j, hj_ne⟩
      have hj_one : v₀.1 j = 1 := (zmod2_ne_zero_iff (v₀.1 j)).mp hj_ne
      have hv₀_zero : ∀ i ∈ I, v₀.1 i = 0 := by
        intro i hi
        have h1 : restrictTo V I u ⟨i, hi⟩ = restrictTo V I w ⟨i, hi⟩ :=
          congr_fun heq ⟨i, hi⟩
        change u.1 i = w.1 i at h1
        exact sub_eq_zero.mpr h1
      have hj_not_mem : j ∉ I := by
        intro hjI
        exact hj_ne (hv₀_zero j hjI)
      have hcard_ins : (insert j I).card = I.card + 1 := by simp [hj_not_mem]
      have hsurj_ins : Function.Surjective (restrictTo V (insert j I)) := by
        intro y
        let y₀ : ↥I → ZMod 2 := fun i ↦ y ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        rcases hsurj y₀ with ⟨v, hv⟩
        let c : ZMod 2 := y ⟨j, Finset.mem_insert_self j I⟩ - v.1 j
        refine ⟨v + c • v₀, ?_⟩
        funext ⟨k, hk⟩
        rcases Finset.mem_insert.mp hk with hkj | hkI
        · change v.1 k + c * v₀.1 k = y ⟨k, hk⟩
          have hvk : v.1 k = v.1 j := congrArg v.1 hkj
          have hv₀k : v₀.1 k = 1 := (congrArg v₀.1 hkj).trans hj_one
          have hyk : y ⟨j, Finset.mem_insert_self j I⟩ = y ⟨k, hk⟩ :=
            congrArg y (Subtype.ext hkj.symm)
          dsimp only [c]
          rw [hvk, hv₀k, hyk, mul_one]
          ring
        · change v.1 k + c * v₀.1 k = y ⟨k, hk⟩
          rw [hv₀_zero k hkI, mul_zero, add_zero]
          exact congr_fun hv ⟨k, hkI⟩
      exact exists_bijective_restrictTo_aux V fuel (insert j I) (by omega) hsurj_ins

/-- Every subspace `V ≤ (Fin n → ZMod 2)` admits a coordinate subset `I` onto which
restriction is bijective. -/
theorem exists_bijective_restrictTo {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ I : Finset (Fin n), Function.Bijective (restrictTo V I) :=
  exists_bijective_restrictTo_aux V n ∅ (by simp) (restrictTo_empty_surjective V)

theorem natCard_subspace {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

theorem ncard_subspace {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (W : Set (Fin n → ZMod 2)).ncard = 2 ^ Module.finrank (ZMod 2) W := by
  change Nat.card W = _
  exact natCard_subspace W

open Classical in
theorem fintypeCard_subspace {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_subspace W

theorem fintypeCard_pi_finset {n : ℕ} (I : Finset (Fin n)) :
    Fintype.card (↥I → ZMod 2) = 2 ^ I.card := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]

theorem card_eq_finrank_of_bijective {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (I : Finset (Fin n)) (hbij : Function.Bijective (restrictTo V I)) :
    I.card = Module.finrank (ZMod 2) V := by
  have h1 : Nat.card V = Nat.card (↥I → ZMod 2) :=
    Nat.card_congr (Equiv.ofBijective (restrictTo V I) hbij)
  rw [natCard_subspace, Nat.card_eq_fintype_card, fintypeCard_pi_finset] at h1
  exact (pow_two_injective h1).symm

theorem finrank_subspace_le {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) V ≤ n := by
  rcases exists_bijective_restrictTo V with ⟨I, hbij⟩
  rw [← card_eq_finrank_of_bijective V I hbij]
  exact le_of_le_of_eq (Finset.card_le_univ I) (Fintype.card_fin n)

open Classical in
/-- The number of coordinates vanishing identically on `V` is at most the codimension
`n - Module.finrank (ZMod 2) V`. -/
theorem card_zero_coords_le_codim {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Finset.univ.filter (fun i : Fin n ↦ ∀ v : V, v.1 i = 0)).card ≤
      n - Module.finrank (ZMod 2) V := by
  rcases exists_bijective_restrictTo V with ⟨I, hbij⟩
  let Z : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ ∀ v : V, v.1 i = 0)
  have hdisj : Disjoint I Z := by
    rw [Finset.disjoint_left]
    intro i hiI hiZ
    have hzero : ∀ v : V, v.1 i = 0 := (Finset.mem_filter.mp hiZ).2
    rcases hbij.2 (fun _ ↦ (1 : ZMod 2)) with ⟨v, hv⟩
    have hv1 : v.1 i = 1 := congr_fun hv ⟨i, hiI⟩
    have hv0 : v.1 i = 0 := hzero v
    have h10 : (1 : ZMod 2) = 0 := hv1.symm.trans hv0
    exact (by decide : (1 : ZMod 2) ≠ 0) h10
  have hunion : (I ∪ Z).card = I.card + Z.card := Finset.card_union_of_disjoint hdisj
  have hle : (I ∪ Z).card ≤ n :=
    le_of_le_of_eq (Finset.card_le_univ (I ∪ Z)) (Fintype.card_fin n)
  have hdim : I.card = Module.finrank (ZMod 2) V := card_eq_finrank_of_bijective V I hbij
  change Z.card ≤ n - Module.finrank (ZMod 2) V
  omega

/-- The subspace `{x ∈ V | x i = 0}` cut out by coordinate `i`. -/
def coordHyperplane {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | x ∈ V ∧ x i = 0}
  add_mem' {a b} ha hb := ⟨V.add_mem ha.1 hb.1, by
    change a i + b i = 0
    rw [ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨V.zero_mem, rfl⟩
  smul_mem' c {a} ha := ⟨V.smul_mem c ha.1, by
    change c * a i = 0
    rw [ha.2, mul_zero]⟩

lemma coordHyperplane_le {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    coordHyperplane V i ≤ V :=
  fun _ hx ↦ hx.1

/-- Decomposition `coordHyperplane V i × ZMod 2 ≃ V` given `v₀ ∈ V` with `v₀ i = 1`. -/
def coordHyperplaneProdEquiv {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (v₀ : V) (hv₀ : v₀.1 i = 1) :
    (coordHyperplane V i × ZMod 2) ≃ V where
  toFun p := ⟨p.1.1 + p.2 • v₀.1, V.add_mem p.1.2.1 (V.smul_mem p.2 v₀.2)⟩
  invFun v :=
    (⟨v.1 - (v.1 i) • v₀.1,
      ⟨V.sub_mem v.2 (V.smul_mem (v.1 i) v₀.2), by
        change v.1 i - (v.1 i) * (v₀.1 i) = 0
        rw [hv₀, mul_one, sub_self]⟩⟩,
     v.1 i)
  left_inv := by
    rintro ⟨⟨w, _, hwi⟩, c⟩
    have hci : (w + c • v₀.1) i = c := by
      change w i + c * v₀.1 i = c
      rw [hwi, hv₀, mul_one, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [hci, add_sub_cancel_right]
    · dsimp only
      exact hci
  right_inv v := by
    apply Subtype.ext
    dsimp only
    exact sub_add_cancel v.1 ((v.1 i) • v₀.1)

theorem finrank_coordHyperplane_add_one {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (i : Fin n) (v₀ : V) (hv₀ : v₀.1 i = 1) :
    Module.finrank (ZMod 2) (coordHyperplane V i) + 1 = Module.finrank (ZMod 2) V := by
  have hcard : Nat.card V = Nat.card (coordHyperplane V i) * 2 := by
    calc
      Nat.card V = Nat.card (coordHyperplane V i × ZMod 2) :=
        Nat.card_congr (coordHyperplaneProdEquiv V i v₀ hv₀).symm
      _ = Nat.card (coordHyperplane V i) * Nat.card (ZMod 2) := by rw [Nat.card_prod]
      _ = Nat.card (coordHyperplane V i) * 2 := by
        have h2 : Nat.card (ZMod 2) = 2 := by
          rw [Nat.card_eq_fintype_card, ZMod.card]
        rw [h2]
  have hpow :
      2 ^ (Module.finrank (ZMod 2) (coordHyperplane V i) + 1) =
        2 ^ Module.finrank (ZMod 2) V := by
    rw [pow_succ, ← natCard_subspace (coordHyperplane V i), ← hcard, natCard_subspace V]
  exact pow_two_injective hpow

end Green89MajorityLowerBound.Internal
