import Mathlib

open Finset
open scoped BigOperators

abbrev Syndrome (t : ℕ) := Fin t → ZMod 2
abbrev CodeCoordinate (t : ℕ) := {i : Syndrome t // i ≠ 0}
abbrev BinaryWord (t : ℕ) := CodeCoordinate t → Bool

def syndrome {t : ℕ} (word : BinaryWord t) : Syndrome t :=
  ∑ i : CodeCoordinate t, if word i then i.val else 0

def flipCodeBit {t : ℕ} (word : BinaryWord t) (i : CodeCoordinate t) : BinaryWord t :=
  Function.update word i (!word i)

private theorem syndrome_add_self {t : ℕ} (x : Syndrome t) : x + x = 0 := by
  funext j
  change x j + x j = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem syndrome_flip {t : ℕ} (word : BinaryWord t) (i : CodeCoordinate t) :
    syndrome (flipCodeBit word i) = syndrome word + i.val := by
  classical
  unfold syndrome
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  have others :
      (∑ j ∈ univ.erase i, (if flipCodeBit word i j then j.val else 0)) =
      ∑ j ∈ univ.erase i, (if word j then j.val else 0) := by
    apply sum_congr rfl
    intro j member
    rw [flipCodeBit, Function.update_of_ne (mem_erase.mp member).1]
  rw [others, flipCodeBit, Function.update_self, add_assoc]
  cases h : word i
  · simp [h]
  · simp [h, syndrome_add_self]

theorem flipCodeBit_involutive {t : ℕ} (word : BinaryWord t) (i : CodeCoordinate t) :
    flipCodeBit (flipCodeBit word i) i = word := by
  funext j
  by_cases same : j = i
  · subst j
    simp [flipCodeBit]
  · simp [flipCodeBit, Function.update_of_ne same]

theorem exists_unique_flip_to_zero_syndrome {t : ℕ} (word : BinaryWord t)
    (nonzero : syndrome word ≠ 0) :
    ∃! i : CodeCoordinate t, syndrome (flipCodeBit word i) = 0 := by
  refine ⟨⟨syndrome word, nonzero⟩, ?_, ?_⟩
  · change syndrome (flipCodeBit word ⟨syndrome word, nonzero⟩) = 0
    rw [syndrome_flip]
    exact syndrome_add_self _
  · intro i clears
    change syndrome (flipCodeBit word i) = 0 at clears
    rw [syndrome_flip] at clears
    apply Subtype.ext
    calc
      i.val = (syndrome word + syndrome word) + i.val := by rw [syndrome_add_self, zero_add]
      _ = syndrome word := by rw [add_assoc, clears, add_zero]


abbrev ZeroSyndromeWords (t : ℕ) := {word : BinaryWord t // syndrome word = 0}

def flipBySyndrome {t : ℕ} (word : BinaryWord t) (s : Syndrome t) : BinaryWord t :=
  if nonzero : s ≠ 0 then flipCodeBit word ⟨s, nonzero⟩ else word

theorem syndrome_flipBy {t : ℕ} (word : BinaryWord t) (s : Syndrome t) :
    syndrome (flipBySyndrome word s) = syndrome word + s := by
  unfold flipBySyndrome
  split
  · exact syndrome_flip word _
  · simp_all

theorem flipBySyndrome_twice {t : ℕ} (word : BinaryWord t) (s : Syndrome t) :
    flipBySyndrome (flipBySyndrome word s) s = word := by
  by_cases nonzero : s ≠ 0
  · simp [flipBySyndrome, nonzero, flipCodeBit_involutive]
  · simp [flipBySyndrome, nonzero]

def splitBinaryWord (t : ℕ) : BinaryWord t ≃ ZeroSyndromeWords t × Syndrome t where
  toFun w := ⟨⟨flipBySyndrome w (syndrome w), by
    rw [syndrome_flipBy, syndrome_add_self]⟩, syndrome w⟩
  invFun p := flipBySyndrome p.1.val p.2
  left_inv w := flipBySyndrome_twice w _
  right_inv p := by
    have hv : syndrome (flipBySyndrome p.1.val p.2) = p.2 := by
      rw [syndrome_flipBy, p.1.property, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change flipBySyndrome (flipBySyndrome p.1.val p.2)
        (syndrome (flipBySyndrome p.1.val p.2)) = p.1.val
      rw [hv, flipBySyndrome_twice]
    · exact hv

theorem card_perfect_hamming_code (t : ℕ) :
    Nat.card (ZeroSyndromeWords t) * 2 ^ t = Nat.card (BinaryWord t) := by
  rw [Nat.card_congr (splitBinaryWord t), Nat.card_prod]
  have size : Nat.card (Syndrome t) = 2 ^ t := by
    simp [Syndrome, Nat.card_eq_fintype_card]
  rw [size]


def headSyndrome (t : ℕ) (two : 2 ≤ t) : Syndrome t :=
  fun j => if j = ⟨0, by omega⟩ then 1 else 0

def secondSyndrome (t : ℕ) (two : 2 ≤ t) : Syndrome t :=
  fun j => if j = ⟨1, by omega⟩ then 1 else 0

def diagonalSyndrome (t : ℕ) (two : 2 ≤ t) : Syndrome t :=
  headSyndrome t two + secondSyndrome t two

def firstSyndromeBit {t : ℕ} (two : 2 ≤ t) (s : Syndrome t) : ZMod 2 :=
  s ⟨0, by omega⟩

def secondSyndromeBit {t : ℕ} (two : 2 ≤ t) (s : Syndrome t) : ZMod 2 :=
  s ⟨1, by omega⟩

theorem firstSyndromeBit_head (t : ℕ) (two : 2 ≤ t) :
    firstSyndromeBit two (headSyndrome t two) = 1 := by
  simp [firstSyndromeBit, headSyndrome]

theorem firstSyndromeBit_diagonal (t : ℕ) (two : 2 ≤ t) :
    firstSyndromeBit two (diagonalSyndrome t two) = 1 := by
  simp [firstSyndromeBit, diagonalSyndrome, headSyndrome, secondSyndrome,
    Pi.add_apply]

theorem headSyndrome_ne_diagonal (t : ℕ) (two : 2 ≤ t) :
    headSyndrome t two ≠ diagonalSyndrome t two := by
  intro same
  have lastBit := congrArg (secondSyndromeBit two) same
  simp [secondSyndromeBit, diagonalSyndrome, headSyndrome, secondSyndrome,
    Pi.add_apply] at lastBit

def assignedSyndrome {t : ℕ} (two : 2 ≤ t) (s : Syndrome t) : Syndrome t :=
  if firstSyndromeBit two s = 1 then headSyndrome t two else diagonalSyndrome t two

def secondaryCode {t : ℕ} (two : 2 ≤ t) (s : Syndrome t) : Prop :=
  s ≠ 0 ∧ (s = headSyndrome t two ∨ s = diagonalSyndrome t two)

theorem secondary_first_bit {t : ℕ} {two : 2 ≤ t} {s : Syndrome t}
    (secondary : secondaryCode two s) : firstSyndromeBit two s = 1 := by
  rcases secondary.2 with h | h
  · rw [h, firstSyndromeBit_head]
  · rw [h, firstSyndromeBit_diagonal]

theorem assignedSyndrome_secondary {t : ℕ} (two : 2 ≤ t) (s : Syndrome t) :
    secondaryCode two (assignedSyndrome two s) := by
  have nonzero : ∀ v : Syndrome t, firstSyndromeBit two v = 1 → v ≠ 0 := by
    rintro v atFirst rfl
    simp [firstSyndromeBit] at atFirst
  unfold assignedSyndrome
  split
  · exact ⟨nonzero _ (firstSyndromeBit_head t two), Or.inl rfl⟩
  · exact ⟨nonzero _ (firstSyndromeBit_diagonal t two), Or.inr rfl⟩

theorem assignedSyndrome_pair {t : ℕ} (two : 2 ≤ t)
    (s k : Syndrome t) (isSecondary : secondaryCode two k) :
    assignedSyndrome two s = k ∨ assignedSyndrome two (s + k) = k := by
  have opposite : firstSyndromeBit two (s + k) = firstSyndromeBit two s + 1 := by
    change firstSyndromeBit two s + firstSyndromeBit two k = _
    rw [secondary_first_bit isSecondary]
  have dichotomy : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases dichotomy (firstSyndromeBit two s) with zero | one
  · have nextOne : firstSyndromeBit two (s + k) = 1 := by simp [opposite, zero]
    rcases isSecondary.2 with hk | hk
    · exact Or.inr (by rw [assignedSyndrome, ite_eq_left nextOne, hk])
    · exact Or.inl (by simp [assignedSyndrome, zero, hk])
  · have nextZero : firstSyndromeBit two (s + k) = 0 := by
      rw [opposite, one]
      decide
    rcases isSecondary.2 with hk | hk
    · exact Or.inl (by simp [assignedSyndrome, one, hk])
    · have nextNotOne : firstSyndromeBit two (s + k) ≠ 1 := by
        rw [nextZero]
        decide
      exact Or.inr (by rw [assignedSyndrome, ite_eq_right nextNotOne, hk])

theorem two_words_assigned_same_syndrome_cannot_sum_to_it {t : ℕ} (two : 2 ≤ t)
    (s r : Syndrome t) (same : assignedSyndrome two s = assignedSyndrome two r) :
    s + r ≠ assignedSyndrome two s := by
  intro equality
  have firstSum := congrArg (firstSyndromeBit two) equality
  change firstSyndromeBit two s + firstSyndromeBit two r =
    firstSyndromeBit two (assignedSyndrome two s) at firstSum
  rw [secondary_first_bit (assignedSyndrome_secondary two s)] at firstSum
  have dichotomy : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases dichotomy (firstSyndromeBit two s) with hs | hs <;>
    rcases dichotomy (firstSyndromeBit two r) with hr | hr
  · simp [hs, hr] at firstSum
  · simp [assignedSyndrome, hs, hr, (headSyndrome_ne_diagonal t two).symm] at same
  · simp [assignedSyndrome, hs, hr, headSyndrome_ne_diagonal t two] at same
  · simp [hs, hr] at firstSum


def blockAdj {t : ℕ} (two : 2 ≤ t) (u v : BinaryWord t) : Prop :=
  (∃ i : CodeCoordinate t, flipCodeBit u i = v) ∧
  (syndrome u = 0 ∨ syndrome v = 0 ∨
    (¬ secondaryCode two (syndrome u) ∧ syndrome v = assignedSyndrome two (syndrome u)) ∨
    (¬ secondaryCode two (syndrome v) ∧ syndrome u = assignedSyndrome two (syndrome v)))

theorem blockAdj_symm {t : ℕ} {two : 2 ≤ t} {u v : BinaryWord t}
    (adjacent : blockAdj two u v) : blockAdj two v u := by
  obtain ⟨⟨i, rfl⟩, oneSide⟩ := adjacent
  exact ⟨⟨i, flipCodeBit_involutive u i⟩, by tauto⟩

theorem block_neighbors_same_syndrome {t : ℕ} {two : 2 ≤ t} {u v w : BinaryWord t}
    (uv : blockAdj two u v) (uw : blockAdj two u w) (same : syndrome v = syndrome w) : v = w := by
  obtain ⟨⟨i, rfl⟩, _⟩ := uv
  obtain ⟨⟨j, rfl⟩, _⟩ := uw
  rw [syndrome_flip, syndrome_flip] at same
  have : i = j := Subtype.ext (add_left_cancel same)
  rw [this]

theorem secondary_of_assigned {t : ℕ} {two : 2 ≤ t} {u v : BinaryWord t}
    (uNonzero : syndrome u ≠ 0) (vNonzero : syndrome v ≠ 0)
    (uSecondary : ¬ secondaryCode two (syndrome u)) (adjacent : blockAdj two u v) :
    syndrome v = assignedSyndrome two (syndrome u) := by
  rcases adjacent.2 with zero | zero | outward | inward
  · exact (uNonzero zero).elim
  · exact (vNonzero zero).elim
  · exact outward.2
  · exact (uSecondary (inward.2 ▸ assignedSyndrome_secondary two (syndrome v))).elim

theorem secondaries_cannot_be_adjacent {t : ℕ} {two : 2 ≤ t} {u v : BinaryWord t}
    (uSecondary : secondaryCode two (syndrome u)) (vSecondary : secondaryCode two (syndrome v)) :
    ¬ blockAdj two u v := by
  rintro ⟨_, zero | zero | outward | inward⟩
  · exact uSecondary.1 zero
  · exact vSecondary.1 zero
  · exact outward.1 uSecondary
  · exact inward.1 vSecondary

theorem zero_code_no_adjacent {t : ℕ} {two : 2 ≤ t} {u v : BinaryWord t}
    (uZero : syndrome u = 0) (vZero : syndrome v = 0) : ¬ blockAdj two u v := by
  rintro ⟨⟨i, rfl⟩, _⟩
  rw [syndrome_flip, uZero, zero_add] at vZero
  exact i.property vZero

theorem block_no_square_with_zero {t : ℕ} {two : 2 ≤ t} {a b c d : BinaryWord t}
    (aZero : syndrome a = 0) (ac : a ≠ c) (bd : b ≠ d)
    (ab : blockAdj two a b) (bc : blockAdj two b c)
    (cd : blockAdj two c d) (da : blockAdj two d a)
    (parallelogram : syndrome a + syndrome c = syndrome b + syndrome d) : False := by
  have bNonzero : syndrome b ≠ 0 := fun zero => zero_code_no_adjacent aZero zero ab
  have dNonzero : syndrome d ≠ 0 := fun zero => zero_code_no_adjacent zero aZero da
  have cNonzero : syndrome c ≠ 0 := fun zero =>
    ac (block_neighbors_same_syndrome (blockAdj_symm ab) bc (aZero.trans zero.symm))
  have notB : ¬ secondaryCode two (syndrome b) := by
    intro bSecondary
    have notC : ¬ secondaryCode two (syndrome c) :=
      fun cSecondary => secondaries_cannot_be_adjacent bSecondary cSecondary bc
    exact bd (block_neighbors_same_syndrome (blockAdj_symm bc) cd
      ((secondary_of_assigned cNonzero bNonzero notC (blockAdj_symm bc)).trans
        (secondary_of_assigned cNonzero dNonzero notC cd).symm))
  have notD : ¬ secondaryCode two (syndrome d) := by
    intro dSecondary
    have notC : ¬ secondaryCode two (syndrome c) :=
      fun cSecondary => secondaries_cannot_be_adjacent cSecondary dSecondary cd
    exact bd (block_neighbors_same_syndrome (blockAdj_symm bc) cd
      ((secondary_of_assigned cNonzero bNonzero notC (blockAdj_symm bc)).trans
        (secondary_of_assigned cNonzero dNonzero notC cd).symm))
  have fromB := secondary_of_assigned bNonzero cNonzero notB bc
  have fromD := secondary_of_assigned dNonzero cNonzero notD (blockAdj_symm cd)
  rw [aZero, zero_add] at parallelogram
  exact two_words_assigned_same_syndrome_cannot_sum_to_it two _ _
    (fromB.symm.trans fromD) (parallelogram.symm.trans fromB)


theorem block_no_square_without_zero {t : ℕ} {two : 2 ≤ t} {a b c d : BinaryWord t}
    (aNonzero : syndrome a ≠ 0) (bNonzero : syndrome b ≠ 0)
    (cNonzero : syndrome c ≠ 0) (dNonzero : syndrome d ≠ 0)
    (ac : a ≠ c) (bd : b ≠ d)
    (ab : blockAdj two a b) (bc : blockAdj two b c)
    (_cd : blockAdj two c d) (da : blockAdj two d a) : False := by
  by_cases aSecondary : secondaryCode two (syndrome a)
  · have notB : ¬ secondaryCode two (syndrome b) :=
      fun bSecondary => secondaries_cannot_be_adjacent aSecondary bSecondary ab
    exact ac (block_neighbors_same_syndrome (blockAdj_symm ab) bc
      ((secondary_of_assigned bNonzero aNonzero notB (blockAdj_symm ab)).trans
        (secondary_of_assigned bNonzero cNonzero notB bc).symm))
  · exact bd (block_neighbors_same_syndrome ab (blockAdj_symm da)
      ((secondary_of_assigned aNonzero bNonzero aSecondary ab).trans
        (secondary_of_assigned aNonzero dNonzero aSecondary (blockAdj_symm da)).symm))

theorem block_no_square {t : ℕ} {two : 2 ≤ t} {a b c d : BinaryWord t}
    (ac : a ≠ c) (bd : b ≠ d)
    (ab : blockAdj two a b) (bc : blockAdj two b c)
    (cd : blockAdj two c d) (da : blockAdj two d a)
    (parallelogram : syndrome a + syndrome c = syndrome b + syndrome d) : False := by
  by_cases aZero : syndrome a = 0
  · exact block_no_square_with_zero aZero ac bd ab bc cd da parallelogram
  by_cases bZero : syndrome b = 0
  · exact block_no_square_with_zero bZero bd ac.symm bc cd da ab
      (parallelogram.symm.trans (add_comm _ _))
  by_cases cZero : syndrome c = 0
  · exact block_no_square_with_zero cZero ac.symm bd.symm cd da ab bc
      (by rw [add_comm (syndrome c), add_comm (syndrome d), parallelogram])
  by_cases dZero : syndrome d = 0
  · exact block_no_square_with_zero dZero bd.symm ac da ab bc cd
      (by rw [add_comm (syndrome d), parallelogram])
  exact block_no_square_without_zero aZero bZero cZero dZero ac bd ab bc cd da


theorem square_flip_directions_agree {t : ℕ} {a b c d : BinaryWord t}
    {i j k l : CodeCoordinate t} (ac : a ≠ c) (bd : b ≠ d)
    (ab : flipCodeBit a i = b) (bc : flipCodeBit b j = c)
    (cd : flipCodeBit c k = d) (da : flipCodeBit d l = a) :
    i = k := by
  have ji : j ≠ i := by
    rintro rfl
    apply ac
    rw [← ab, flipCodeBit_involutive] at bc
    exact bc
  have li : l ≠ i := by
    rintro rfl
    apply bd
    rw [← da, flipCodeBit_involutive] at ab
    exact ab.symm
  by_contra different
  have bAt := congrFun ab i
  have cAt := congrFun bc i
  have dAt := congrFun cd i
  have aAt := congrFun da i
  simp only [flipCodeBit, Function.update_self] at bAt
  simp only [flipCodeBit, Function.update_of_ne ji.symm] at cAt
  simp only [flipCodeBit, Function.update_of_ne different] at dAt
  simp only [flipCodeBit, Function.update_of_ne li.symm] at aAt
  have notSelf := bAt.trans (cAt.trans (dAt.trans aAt))
  cases h : a i <;> simp [h] at notSelf

theorem block_adj_no_four_cycle {t : ℕ} {two : 2 ≤ t} {a b c d : BinaryWord t}
    (ac : a ≠ c) (bd : b ≠ d)
    (ab : blockAdj two a b) (bc : blockAdj two b c)
    (cd : blockAdj two c d) (da : blockAdj two d a) : False := by
  obtain ⟨i, hi⟩ := ab.1
  obtain ⟨j, hj⟩ := bc.1
  obtain ⟨k, hk⟩ := cd.1
  obtain ⟨l, hl⟩ := da.1
  have same := square_flip_directions_agree ac bd hi hj hk hl
  have bS := congrArg syndrome hi
  have dS := congrArg syndrome hk
  rw [syndrome_flip] at bS dS
  apply block_no_square ac bd ab bc cd da
  rw [← bS, ← dS, ← same]
  rw [add_add_add_comm (syndrome a) i.val (syndrome c) i.val,
    syndrome_add_self, add_zero]

theorem zero_code_dominates {t : ℕ} (two : 2 ≤ t) (w : BinaryWord t)
    (outside : syndrome w ≠ 0) :
    ∃ z : BinaryWord t, syndrome z = 0 ∧ blockAdj two w z := by
  obtain ⟨i, zero, _⟩ := exists_unique_flip_to_zero_syndrome w outside
  exact ⟨flipCodeBit w i, zero, ⟨⟨i, rfl⟩, Or.inr (Or.inl zero)⟩⟩

theorem secondary_code_dominates {t : ℕ} (two : 2 ≤ t) (w : BinaryWord t)
    (outside : ¬ secondaryCode two (syndrome w)) :
    ∃ z : BinaryWord t, secondaryCode two (syndrome z) ∧ blockAdj two w z := by
  let chosen := assignedSyndrome two (syndrome w)
  have secondary : secondaryCode two chosen := assignedSyndrome_secondary two _
  have distinct : syndrome w + chosen ≠ 0 := by
    intro sumZero
    apply outside
    have same : syndrome w = chosen := by
      calc
        syndrome w = (syndrome w + chosen) + chosen := by
          rw [add_assoc, syndrome_add_self, add_zero]
        _ = chosen := by rw [sumZero, zero_add]
    rwa [same]
  let i : CodeCoordinate t := ⟨syndrome w + chosen, distinct⟩
  have h : syndrome (flipCodeBit w i) = chosen := by
    rw [syndrome_flip]
    change syndrome w + (syndrome w + chosen) = chosen
    rw [← add_assoc, syndrome_add_self, zero_add]
  exact ⟨flipCodeBit w i, h.symm ▸ secondary, ⟨⟨i, rfl⟩, Or.inr (Or.inr (Or.inl ⟨outside, h⟩))⟩⟩


def markedBlock {t : ℕ} (two : 2 ≤ t) (w : BinaryWord t) : Prop :=
  syndrome w = 0 ∨ secondaryCode two (syndrome w)

theorem block_adj_has_marked_endpoint {t : ℕ} {two : 2 ≤ t} {u v : BinaryWord t}
    (adj : blockAdj two u v) : markedBlock two u ∨ markedBlock two v := by
  rcases adj.2 with hu | hv | huv | hvu
  · exact Or.inl (Or.inl hu)
  · exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inr (huv.2 ▸ assignedSyndrome_secondary two _))
  · exact Or.inl (Or.inr (hvu.2 ▸ assignedSyndrome_secondary two _))

theorem block_cross_center {t : ℕ} {two : 2 ≤ t} {u : BinaryWord t}
    (marked : markedBlock two u) :
    ∃ v, blockAdj two u v ∧
      ((syndrome u = 0 ∧ secondaryCode two (syndrome v)) ∨
      (secondaryCode two (syndrome u) ∧ syndrome v = 0)) := by
  rcases marked with zero | secondary
  · have outside : ¬secondaryCode two (syndrome u) := fun h => h.1 zero
    obtain ⟨v, vSecondary, adj⟩ := secondary_code_dominates two u outside
    exact ⟨v, adj, Or.inl ⟨zero, vSecondary⟩⟩
  · obtain ⟨v, vZero, adj⟩ := zero_code_dominates two u secondary.1
    exact ⟨v, adj, Or.inr ⟨secondary, vZero⟩⟩

theorem flipCodeBit_commute {t : ℕ} (w : BinaryWord t) {i j : CodeCoordinate t}
    (different : i ≠ j) :
    flipCodeBit (flipCodeBit w i) j = flipCodeBit (flipCodeBit w j) i := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [flipCodeBit, Function.update_of_ne different]
  by_cases hj : k = j
  · subst k
    simp [flipCodeBit, Function.update_of_ne different.symm]
  · simp [flipCodeBit, Function.update_of_ne hi, Function.update_of_ne hj]

theorem block_closes_missing_at_center {t : ℕ} {two : 2 ≤ t} {u v : BinaryWord t}
    {i : CodeCoordinate t} (flip : flipCodeBit u i = v)
    (marked : markedBlock two u) (outside : ¬markedBlock two v)
    (missing : ¬ blockAdj two u v) :
    ∃ j : CodeCoordinate t, j ≠ i ∧
      blockAdj two u (flipCodeBit u j) ∧ blockAdj two v (flipCodeBit v j) ∧
      blockAdj two (flipCodeBit u j) (flipCodeBit v j) := by
  have nonzero : syndrome v ≠ 0 := fun zero => outside (Or.inl zero)
  have notSecondary : ¬ secondaryCode two (syndrome v) := fun secondary =>
    outside (Or.inr secondary)
  have center : secondaryCode two (syndrome u) := marked.resolve_left
    (fun zero => missing ⟨⟨i, flip⟩, Or.inl zero⟩)
  have vSyndrome := (congrArg syndrome flip).symm.trans (syndrome_flip u i)
  let j : CodeCoordinate t := ⟨syndrome v, nonzero⟩
  have diff : j ≠ i := by
    intro bad
    have h : syndrome v = i.val := congrArg Subtype.val bad
    exact center.1 (add_right_cancel (vSyndrome.symm.trans (h.trans (zero_add _).symm)))
  have movedOutside : syndrome (flipCodeBit v j) = 0 := by
    rw [syndrome_flip]
    exact syndrome_add_self _
  have movedCenter : syndrome (flipCodeBit u j) = syndrome v + syndrome u := by
    rw [syndrome_flip, add_comm]
  have notChosen : assignedSyndrome two (syndrome v) ≠ syndrome u := by
    intro h
    exact missing ⟨⟨i, flip⟩, Or.inr (Or.inr (Or.inr ⟨notSecondary, h.symm⟩))⟩
  by_cases movedSecondary : secondaryCode two (syndrome (flipCodeBit u j))
  · let k : CodeCoordinate t := ⟨syndrome u, center.1⟩
    have kDifferent : k ≠ i := by
      intro bad
      have h : syndrome u = i.val := congrArg Subtype.val bad
      exact nonzero (by rw [vSyndrome, ← h, syndrome_add_self])
    have movedU : syndrome (flipCodeBit u k) = 0 := by
      rw [syndrome_flip]
      exact syndrome_add_self _
    have movedV : syndrome (flipCodeBit v k) = syndrome (flipCodeBit u j) := by
      rw [syndrome_flip, movedCenter]
    have vFirst : firstSyndromeBit two (syndrome v) = 0 := by
      have sumFirst := secondary_first_bit movedSecondary
      rw [movedCenter] at sumFirst
      change firstSyndromeBit two (syndrome v) + firstSyndromeBit two (syndrome u) = 1 at sumFirst
      rw [secondary_first_bit center] at sumFirst
      exact add_right_cancel (sumFirst.trans (zero_add _).symm)
    have chosen : assignedSyndrome two (syndrome v) = diagonalSyndrome t two := by
      simp [assignedSyndrome, vFirst]
    have uIsHead : syndrome u = headSyndrome t two :=
      center.2.resolve_right (fun h => notChosen (chosen.trans h.symm))
    have movedVNotHead : syndrome (flipCodeBit v k) ≠ headSyndrome t two := by
      intro bad
      apply nonzero
      apply add_right_cancel (b := syndrome u)
      rw [← movedCenter, ← movedV, bad, uIsHead, zero_add]
    have movedVAssigned : syndrome (flipCodeBit v k) = assignedSyndrome two (syndrome v) := by
      rw [chosen]
      rw [← movedV] at movedSecondary
      exact movedSecondary.2.resolve_left movedVNotHead
    refine ⟨k, kDifferent, ⟨⟨k, rfl⟩, Or.inr (Or.inl movedU)⟩,
      ⟨⟨k, rfl⟩, Or.inr (Or.inr (Or.inl ⟨notSecondary, movedVAssigned⟩))⟩,
      ⟨⟨i, ?_⟩, Or.inl movedU⟩⟩
    rw [flipCodeBit_commute u kDifferent, flip]
  · have chosen : assignedSyndrome two (syndrome (flipCodeBit u j)) = syndrome u := by
      rw [movedCenter]
      exact (assignedSyndrome_pair two _ _ center).resolve_left notChosen
    refine ⟨j, diff, ⟨⟨j, rfl⟩, Or.inr (Or.inr (Or.inr
      ⟨movedSecondary, chosen.symm⟩))⟩,
      ⟨⟨j, rfl⟩, Or.inr (Or.inl movedOutside)⟩,
      ⟨⟨i, ?_⟩, Or.inr (Or.inl movedOutside)⟩⟩
    rw [flipCodeBit_commute u diff, flip]
