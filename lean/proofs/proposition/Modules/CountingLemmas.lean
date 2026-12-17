import ProductConstruction

open Finset
open scoped BigOperators

theorem cubeParity_sum {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι ⊕ κ → Bool) :
    cubeParity w = cubeParity (w ∘ Sum.inl) + cubeParity (w ∘ Sum.inr) := by
  unfold cubeParity
  rw [Fintype.sum_sum_type]
  rfl

theorem edge_fibre_card {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι)
    (distinct : i ≠ j) (p : ZMod 2) :
    4 * (univ.filter fun w : ι → Bool => w i = false ∧ edgeParity w i = p).card
      ≤ Fintype.card (ι → Bool) := by
  let S := univ.filter fun w : ι → Bool => w i = false ∧ edgeParity w i = p
  let move : ((ι → Bool) × Bool) × Bool → (ι → Bool) := fun a =>
    let w := if a.1.2 then cubeFlip a.1.1 j else a.1.1
    if a.2 then cubeFlip w i else w
  have inj : Set.InjOn move ↑((S ×ˢ (univ : Finset Bool)) ×ˢ (univ : Finset Bool)) := by
    rintro ⟨⟨v, b⟩, c⟩ hv ⟨⟨w, e⟩, f⟩ hw eq
    obtain ⟨vi, vp⟩ := (mem_filter.mp (mem_product.mp (mem_product.mp hv).1).1).2
    obtain ⟨wi, wp⟩ := (mem_filter.mp (mem_product.mp (mem_product.mp hw).1).1).2
    change v i = false at vi
    change w i = false at wi
    change edgeParity v i = p at vp
    change edgeParity w i = p at wp
    let va := if b then cubeFlip v j else v
    let wa := if e then cubeFlip w j else w
    have vai : va i = false := by
      cases b <;> simp [va, vi, cubeFlip_away v distinct]
    have wai : wa i = false := by
      cases e <;> simp [wa, wi, cubeFlip_away w distinct]
    change (if c then cubeFlip va i else va) = (if f then cubeFlip wa i else wa) at eq
    have last : c = f := by
      have atI := congrFun eq i
      cases c <;> cases f <;> simp [cubeFlip_at, vai, wai] at atI ⊢
    subst f
    have middle : va = wa := by
      cases c
      · exact eq
      · exact (cubeFlip_twice va i).symm.trans
          ((congrArg (fun x => cubeFlip x i) eq).trans (cubeFlip_twice wa i))
    have second : b = e := by
      have parity := congrArg (fun x => edgeParity x i) middle
      cases b <;> cases e <;> simp [va, wa, edgeParity_flip_across _ distinct, vp, wp] at parity ⊢
    subst e
    have first : v = w := by
      cases b
      · exact middle
      · exact (cubeFlip_twice v j).symm.trans
          ((congrArg (fun x => cubeFlip x j) middle).trans (cubeFlip_twice w j))
    subst w
    rfl
  have count := card_le_univ (((S ×ˢ (univ : Finset Bool)) ×ˢ (univ : Finset Bool)).image move)
  rw [card_image_of_injOn inj, card_product, card_product] at count
  simp only [card_univ, Fintype.card_bool] at count
  change 4 * S.card ≤ Fintype.card (ι → Bool)
  omega

theorem false_bit_fibre_card {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    2 * (univ.filter fun w : ι → Bool => w i = false).card ≤ Fintype.card (ι → Bool) := by
  let S := univ.filter fun w : ι → Bool => w i = false
  let move : (ι → Bool) × Bool → (ι → Bool) := fun a =>
    if a.2 then cubeFlip a.1 i else a.1
  have inj : Set.InjOn move ↑(S ×ˢ (univ : Finset Bool)) := by
    rintro ⟨v, b⟩ hv ⟨w, c⟩ hw eq
    have vi := (mem_filter.mp (mem_product.mp hv).1).2
    have wi := (mem_filter.mp (mem_product.mp hw).1).2
    change v i = false at vi
    change w i = false at wi
    have bit := congrFun eq i
    have sameBit : b = c := by
      cases b <;> cases c <;> simp [move, cubeFlip_at, vi, wi] at bit ⊢
    subst c
    have sameWord : v = w := by
      cases b
      · exact eq
      · exact (cubeFlip_twice v i).symm.trans
          ((congrArg (fun w => cubeFlip w i) eq).trans (cubeFlip_twice w i))
    subst w
    rfl
  have count := card_le_univ ((S ×ˢ (univ : Finset Bool)).image move)
  rw [card_image_of_injOn inj, card_product] at count
  simpa [S, Nat.mul_comm] using count

theorem card_codeCoordinate (t : ℕ) : Fintype.card (CodeCoordinate t) + 1 = 2 ^ t := by
  classical
  have q : Fintype.card (Syndrome t) = 2 ^ t := by simp [Syndrome]
  have hzero : ({0} : Finset (Syndrome t)) ⊆ univ := subset_univ _
  have cardComplement := card_sdiff_of_subset hzero
  have comp : univ \ ({0} : Finset (Syndrome t)) = univ.filter (· ≠ 0) := by
    ext x
    simp
  rw [comp, ← Fintype.card_subtype, card_univ, card_singleton, q] at cardComplement
  change Fintype.card (CodeCoordinate t) = 2 ^ t - 1 at cardComplement
  have pos : 0 < 2 ^ t := by positivity
  omega

theorem syndrome_fibre_card (t : ℕ) (s : Syndrome t) :
    (univ.filter fun w : BinaryWord t => syndrome w = s).card = Nat.card (ZeroSyndromeWords t) := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine {
    toFun := fun w => ⟨flipBySyndrome w.val s, ?_⟩
    invFun := fun w => ⟨flipBySyndrome w.val s, ?_⟩
    left_inv := fun w => Subtype.ext (flipBySyndrome_twice w.val s)
    right_inv := fun w => Subtype.ext (flipBySyndrome_twice w.val s) }
  · rw [syndrome_flipBy, w.property]
    funext i
    change s i + s i = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · rw [syndrome_flipBy, w.property, zero_add]


noncomputable def markedWords {t : ℕ} (two : 2 ≤ t) : Finset (BinaryWord t) := by
  classical exact univ.filter (markedBlock two)

noncomputable def unmarkedWords {t : ℕ} (two : 2 ≤ t) : Finset (BinaryWord t) := by
  classical exact univ.filter fun w => ¬ markedBlock two w

theorem card_markedWords {t : ℕ} (two : 2 ≤ t) :
    (markedWords two).card = 3 * Nat.card (ZeroSyndromeWords t) := by
  classical
  let rows : Finset (Syndrome t) := {0, headSyndrome t two, diagonalSyndrome t two}
  let fibre (s : Syndrome t) := univ.filter fun w : BinaryWord t => syndrome w = s
  have diagonal : diagonalSyndrome t two ≠ 0 := by
    intro h
    have first := firstSyndromeBit_diagonal t two
    rw [h] at first
    simp [firstSyndromeBit] at first
  have head : headSyndrome t two ≠ 0 := by
    intro h
    have first := firstSyndromeBit_head t two
    rw [h] at first
    simp [firstSyndromeBit] at first
  have cardRows : rows.card = 3 := by
    simp [rows, head.symm, diagonal.symm, headSyndrome_ne_diagonal t two]
  have eq : markedWords two = rows.biUnion fibre := by
    ext w
    simp only [markedWords, mem_filter, mem_univ, true_and, mem_biUnion, rows, mem_insert,
      mem_singleton, fibre]
    unfold markedBlock secondaryCode
    constructor
    · rintro (hz | ⟨_, hd | hd⟩)
      · exact ⟨0, Or.inl rfl, hz⟩
      · exact ⟨_, Or.inr (Or.inl rfl), hd⟩
      · exact ⟨_, Or.inr (Or.inr rfl), hd⟩
    · rintro ⟨s, rfl | rfl | rfl, hs⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hs ▸ head, Or.inl hs⟩
      · exact Or.inr ⟨hs ▸ diagonal, Or.inr hs⟩
  rw [eq, card_biUnion]
  · simp [fibre, syndrome_fibre_card, cardRows]
  · intro a _ b _ distinct
    apply disjoint_left.mpr
    intro w ha hb
    exact distinct ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem card_unmarkedWords {t : ℕ} (two : 2 ≤ t) :
    (unmarkedWords two).card =
      Nat.card (ZeroSyndromeWords t) * (2 ^ t - 3) := by
  classical
  have sumCards := card_filter_add_card_filter_not (s := (univ : Finset (BinaryWord t)))
    (p := markedBlock two)
  change (markedWords two).card + (unmarkedWords two).card =
    (univ : Finset (BinaryWord t)).card at sumCards
  rw [card_markedWords, card_univ, ← Nat.card_eq_fintype_card,
    ← card_perfect_hamming_code] at sumCards
  have large : 3 ≤ 2 ^ t := by
    have : 4 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) two
    omega
  exact Nat.add_left_cancel (show 3 * Nat.card (ZeroSyndromeWords t) + _ =
      3 * Nat.card (ZeroSyndromeWords t) + _ by
    rw [sumCards, mul_comm 3, ← Nat.mul_add, Nat.add_sub_of_le large])

theorem rest_card {t r : ℕ} :
    Fintype.card ((CodeCoordinate t ⊕ Fin r) → Bool) =
      Fintype.card (BinaryWord t) * Fintype.card (Fin r → Bool) := by
  simp [BinaryWord, Fintype.card_sum, pow_add]
