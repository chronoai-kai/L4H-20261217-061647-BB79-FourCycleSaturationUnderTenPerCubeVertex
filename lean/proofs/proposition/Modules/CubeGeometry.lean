import Target
import Mathlib

open Finset
open scoped BigOperators

def cubeFlip {ι : Type} [DecidableEq ι] (w : ι → Bool) (i : ι) : ι → Bool :=
  Function.update w i (!w i)

theorem cubeFlip_at {ι : Type} [DecidableEq ι] (w : ι → Bool) (i : ι) :
    cubeFlip w i i = !w i := by simp [cubeFlip]

theorem cubeFlip_away {ι : Type} [DecidableEq ι] (w : ι → Bool) {i j : ι}
    (different : j ≠ i) : cubeFlip w i j = w j := by
  simp [cubeFlip, Function.update_of_ne different]

theorem cubeFlip_ne {ι : Type} [DecidableEq ι] (w : ι → Bool) (i : ι) :
    cubeFlip w i ≠ w := by
  intro same
  have bit := congrFun same i
  rw [cubeFlip_at] at bit
  cases h : w i <;> simp [h] at bit

theorem cubeFlip_twice {ι : Type} [DecidableEq ι] (w : ι → Bool) (i : ι) :
    cubeFlip (cubeFlip w i) i = w := by
  funext j
  by_cases same : j = i
  · subst j
    simp [cubeFlip_at]
  · simp [cubeFlip_away, same]

theorem cubeFlip_comm {ι : Type} [DecidableEq ι] (w : ι → Bool) (i j : ι) :
    cubeFlip (cubeFlip w i) j = cubeFlip (cubeFlip w j) i := by
  by_cases different : i = j
  · rw [different]
  funext k
  by_cases hi : k = i
  · subst k
    simp [cubeFlip_at, cubeFlip_away, different]
  by_cases hj : k = j
  · subst k
    have reverse : j ≠ i := Ne.symm different
    simp [cubeFlip_at, cubeFlip_away, reverse]
  · simp [cubeFlip_away, hi, hj]

theorem cubeFlip_injective_coord {ι : Type} [DecidableEq ι] (w : ι → Bool) :
    Function.Injective (cubeFlip w) := by
  intro i j same
  by_contra different
  apply cubeFlip_ne w i
  have h := congrFun same i
  rw [cubeFlip_away w different] at h
  funext k
  by_cases hki : k = i
  · rwa [hki]
  · exact cubeFlip_away w hki

def cubeParity {ι : Type} [Fintype ι] (w : ι → Bool) : ZMod 2 :=
  ∑ i, if w i then 1 else 0

theorem cubeParity_flip {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → Bool) (i : ι) : cubeParity (cubeFlip w i) = cubeParity w + 1 := by
  unfold cubeParity
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  have agrees : (∑ j ∈ univ.erase i, (if cubeFlip w i j then 1 else 0 : ZMod 2)) =
      ∑ j ∈ univ.erase i, (if w j then 1 else 0 : ZMod 2) := by
    apply sum_congr rfl
    intro j hj
    rw [cubeFlip_away w (mem_erase.mp hj).1]
  rw [agrees, cubeFlip_at, add_assoc]
  cases h : w i
  · simp
  · simp [show (1 : ZMod 2) + 1 = 0 by decide]

def edgeParity {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → Bool) (i : ι) : ZMod 2 :=
  cubeParity (Function.update w i false)

theorem edgeParity_flip_along {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → Bool) (i : ι) : edgeParity (cubeFlip w i) i = edgeParity w i := by
  unfold edgeParity
  congr 1
  funext j
  by_cases hi : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hi, cubeFlip_away w hi]

theorem edgeParity_flip_across {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : ι → Bool) {i j : ι} (different : i ≠ j) :
    edgeParity (cubeFlip w j) i = edgeParity w i + 1 := by
  unfold edgeParity
  rw [← cubeParity_flip _ j]
  congr 1
  funext k
  by_cases hi : k = i
  · subst k
    simp [cubeFlip_away _ different]
  by_cases hj : k = j
  · subst k
    simp [cubeFlip_at, Function.update_of_ne different.symm]
  · simp [Function.update_of_ne hi, cubeFlip_away _ hj]

theorem cube600_pair_iff_flip {d : ℕ} (u v : V600 d) :
    ({u, v} : Finset (V600 d)) ∈ cube600 d ↔ ∃ i : Fin d, cubeFlip u i = v := by
  classical
  have ordered : ∀ a b : V600 d, (univ.filter fun i => a i ≠ b i).card = 1 ↔
      ∃ i : Fin d, cubeFlip a i = b := by
    intro a b
    rw [card_eq_one]
    constructor
    · rintro ⟨i, indices⟩
      refine ⟨i, ?_⟩
      funext j
      by_cases same : j = i
      · subst j
        have member : i ∈ (univ.filter fun k => a k ≠ b k) := by rw [indices]; simp
        have diff : a i ≠ b i := (mem_filter.mp member).2
        rw [cubeFlip_at]
        cases ha : a i <;> cases hb : b i <;> simp_all
      · rw [cubeFlip_away a same]
        by_contra diff
        exact same (by
          have h : j ∈ (univ.filter fun k => a k ≠ b k) :=
            mem_filter.mpr ⟨mem_univ j, diff⟩
          simpa [indices] using h)
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      ext j
      by_cases equal : j = i
      · subst j
        rw [mem_filter, cubeFlip_at]
        cases a i <;> simp
      · simp [cubeFlip_away a equal, equal]
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp h
    obtain ⟨b, hb, pair⟩ := mem_image.mp ha
    obtain ⟨i, hi⟩ := (ordered a b).1 (mem_filter.mp hb).2
    have different : a ≠ b := fun same => cubeFlip_ne a i (hi.trans same.symm)
    have hu : u = a ∨ u = b := by
      have member : u ∈ ({a, b} : Finset (V600 d)) := by rw [pair]; simp
      simpa using member
    have hv : v = a ∨ v = b := by
      have member : v ∈ ({a, b} : Finset (V600 d)) := by rw [pair]; simp
      simpa using member
    have huv : u ≠ v := by
      intro same
      rw [same] at pair
      have ha : a ∈ ({v, v} : Finset (V600 d)) := by rw [← pair]; simp
      have hb : b ∈ ({v, v} : Finset (V600 d)) := by rw [← pair]; simp
      exact different ((by simpa using ha : a = v).trans (by simpa using hb : b = v).symm)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact ⟨i, hi⟩
    · exact ⟨i, by rw [← hi, cubeFlip_twice]⟩
    · exact (huv rfl).elim
  · intro h
    exact mem_biUnion.mpr ⟨u, mem_univ _, mem_image.mpr
      ⟨v, mem_filter.mpr ⟨mem_univ _, (ordered u v).2 h⟩, rfl⟩⟩


theorem cube_square_opposite_directions {ι : Type} [DecidableEq ι]
    {a b c d : ι → Bool} {i j k l : ι}
    (ac : a ≠ c) (bd : b ≠ d)
    (ab : cubeFlip a i = b) (bc : cubeFlip b j = c)
    (cd : cubeFlip c k = d) (da : cubeFlip d l = a) :
    i = k ∧ j = l ∧ i ≠ j := by
  have opposite : ∀ (a b c d : ι → Bool) (i j k l : ι),
      a ≠ c → b ≠ d →
      cubeFlip a i = b → cubeFlip b j = c →
      cubeFlip c k = d → cubeFlip d l = a → i = k := by
    intro a b c d i j k l ac bd ab bc cd da
    have ji : j ≠ i := by
      rintro rfl
      rw [← ab, cubeFlip_twice] at bc
      exact ac bc
    have li : l ≠ i := by
      rintro rfl
      rw [← da, cubeFlip_twice] at ab
      exact bd ab.symm
    by_contra different
    have bAt := congrFun ab i
    have cAt := congrFun bc i
    have dAt := congrFun cd i
    have aAt := congrFun da i
    rw [cubeFlip_at] at bAt
    rw [cubeFlip_away _ (Ne.symm ji)] at cAt
    rw [cubeFlip_away _ different] at dAt
    rw [cubeFlip_away _ (Ne.symm li)] at aAt
    have changed := bAt.trans (cAt.trans (dAt.trans aAt))
    cases h : a i <;> simp [h] at changed
  refine ⟨opposite a b c d i j k l ac bd ab bc cd da,
    opposite b c d a j k l i bd ac.symm bc cd da ab, ?_⟩
  rintro rfl
  rw [← ab, cubeFlip_twice] at bc
  exact ac bc

theorem cube_rectangle_mem_cycles600 {d : ℕ} (a : V600 d) {i j : Fin d} (diff : i ≠ j) :
    ∃ cycle ∈ cycles600 d 4,
      ∀ e ∈ cycle, e = ({a, cubeFlip a i} : Finset (V600 d)) ∨
        e = {a, cubeFlip a j} ∨ e = {cubeFlip a i, cubeFlip (cubeFlip a i) j} ∨
        e = {cubeFlip a j, cubeFlip (cubeFlip a i) j} := by
  classical
  let b := cubeFlip a i
  let c := cubeFlip b j
  let e := cubeFlip a j
  let f : Fin 4 → V600 d := ![a, b, c, e]
  have ab : a ≠ b := (cubeFlip_ne _ _).symm
  have ae : a ≠ e := (cubeFlip_ne _ _).symm
  have bc : b ≠ c := (cubeFlip_ne _ _).symm
  have be : b ≠ e := fun h => diff (cubeFlip_injective_coord a h)
  have ac : a ≠ c := by
    intro same
    apply be
    change b = cubeFlip a j
    rw [same]
    exact (cubeFlip_twice b j).symm
  have ec : e ≠ c := by
    change cubeFlip a j ≠ cubeFlip (cubeFlip a i) j
    rw [cubeFlip_comm a i j]
    exact (cubeFlip_ne _ _).symm
  have fInjective : ∀ x y, f x = f y → x = y := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp_all [f, eq_comm]
  have edges :
      ({a, b} : Finset (V600 d)) ∈ cube600 d ∧
      ({b, c} : Finset (V600 d)) ∈ cube600 d ∧
      ({c, e} : Finset (V600 d)) ∈ cube600 d ∧
      ({e, a} : Finset (V600 d)) ∈ cube600 d := by
    refine ⟨(cube600_pair_iff_flip _ _).2 ⟨i, rfl⟩,
      (cube600_pair_iff_flip _ _).2 ⟨j, rfl⟩,
      (cube600_pair_iff_flip _ _).2 ⟨i, ?_⟩,
      (cube600_pair_iff_flip _ _).2 ⟨j, cubeFlip_twice _ _⟩⟩
    change cubeFlip (cubeFlip (cubeFlip a i) j) i = cubeFlip a j
    rw [cubeFlip_comm a i j, cubeFlip_twice]
  have host : circ600 f ⊆ cube600 d := by
    intro edge member
    obtain ⟨k, _, rfl⟩ := mem_image.mp member
    fin_cases k
    · exact edges.1
    · exact edges.2.1
    · exact edges.2.2.1
    · exact edges.2.2.2
  refine ⟨circ600 f, mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, fInjective, host⟩, rfl⟩, ?_⟩
  intro edge member
  obtain ⟨k, _, rfl⟩ := mem_image.mp member
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))
  · exact Or.inr (Or.inl (Finset.pair_comm _ _))
