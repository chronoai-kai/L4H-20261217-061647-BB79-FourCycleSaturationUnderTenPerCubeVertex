import CubeTransport
import CountingLemmas

open Finset
open scoped BigOperators

noncomputable def edgeImages {t r : ℕ} {α : Type} [DecidableEq α]
    (emit : ProductVertex t r → ProductDirection t r → α)
    (p : ProductVertex t r → ProductDirection t r → Prop) : Finset α := by
  classical
  exact (univ.filter fun x : ProductVertex t r × ProductDirection t r => p x.1 x.2).image
    fun x => emit x.1 x.2

theorem mem_edgeImages {t r : ℕ} {α : Type} [DecidableEq α]
    (emit : ProductVertex t r → ProductDirection t r → α)
    (p : ProductVertex t r → ProductDirection t r → Prop) (x : α) :
    x ∈ edgeImages emit p ↔ ∃ w i, p w i ∧ emit w i = x := by
  classical
  unfold edgeImages
  simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists]

def swapEdgeTest {t r : ℕ} (p : ProductVertex t r → ProductDirection t r → Prop)
    (w : ProductVertex t r) (i : ProductDirection t r) : Prop :=
  p (swapBlocks w) (swapDirection i)

def swapEmitter {t r : ℕ} {α : Type} (emit : ProductVertex t r → ProductDirection t r → α)
    (w : ProductVertex t r) (i : ProductDirection t r) : α :=
  emit (swapBlocks w) (swapDirection i)

theorem edgeImages_swap {t r : ℕ} {α : Type} [DecidableEq α]
    (emit : ProductVertex t r → ProductDirection t r → α)
    (p : ProductVertex t r → ProductDirection t r → Prop) :
    edgeImages emit (swapEdgeTest p) = edgeImages (swapEmitter emit) p := by
  ext x
  rw [mem_edgeImages, mem_edgeImages]
  constructor <;> rintro ⟨w, i, hp, eq⟩ <;> refine ⟨swapBlocks w, swapDirection i, ?_, ?_⟩
  · exact hp
  · simpa [swapEmitter, swapBlocks_twice, swapDirection_twice] using eq
  · simpa [swapEdgeTest, swapBlocks_twice, swapDirection_twice] using hp
  · exact eq

theorem swapEmitter_reverse {t r : ℕ} {α : Type} (emit : ProductVertex t r → ProductDirection t r → α)
    (reverse : ∀ w i, emit (productFlip w i) i = emit w i)
    (w : ProductVertex t r) (i : ProductDirection t r) :
    swapEmitter emit (productFlip w i) i = swapEmitter emit w i := by
  unfold swapEmitter
  rw [swapBlocks_flip, reverse]

def leftBlockTest {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r) :
    ProductDirection t r → Prop
  | .inl i => ¬markedBlock two w.2.1 ∧ blockAdj two w.1 (cubeFlip w.1 i)
  | .inr _ => False

def leftParityTest {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r) :
    ProductDirection t r → Prop
  | .inl _ => False
  | .inr i => eligibleCenter two w.1 (restParity w i)

def leftDoubleTest {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r) :
    ProductDirection t r → Prop
  | .inl i => doubleMarked two w ∨ doubleMarked two (productFlip w (.inl i))
  | .inr _ => False

def tailDoubleTest {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r) :
    ProductDirection t r → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr _) => doubleMarked two w

def leftSecondaryTest {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r) :
    ProductDirection t r → Prop
  | .inl i => secondaryCode two (syndrome w.1) ∧ secondaryCode two (syndrome (cubeFlip w.1 i))
  | .inr _ => False

noncomputable def coordinateFor {t : ℕ} (two : 2 ≤ t) (s : Syndrome t) : CodeCoordinate t :=
  if hs : s = 0 then ⟨assignedSyndrome two 0, (assignedSyndrome_secondary two 0).1⟩ else ⟨s, hs⟩

theorem coordinateFor_eq {t : ℕ} (two : 2 ≤ t) (i : CodeCoordinate t) :
    coordinateFor two i.val = i := by
  unfold coordinateFor
  split
  · rename_i h
    exact (i.property h).elim
  · rfl

theorem sameSyndrome_cancel {t : ℕ} (x y : Syndrome t) :
    x + (x + y) = y := by
  funext j
  change x j + (x j + y j) = y j
  have cancel : x j + x j = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [← add_assoc, cancel, zero_add]

theorem card_left_block {t r : ℕ} {α : Type} [DecidableEq α]
    (two : 2 ≤ t) (emit : ProductVertex t r → ProductDirection t r → α)
    (reverse : ∀ w i, emit (productFlip w i) i = emit w i) :
    (edgeImages emit (leftBlockTest two)).card ≤ 2 * Fintype.card (BinaryWord t) *
      (unmarkedWords two).card * Fintype.card (Fin r → Bool) := by
  classical
  let domain : Finset (ProductVertex t r) := univ ×ˢ (unmarkedWords two ×ˢ univ)
  let toZero (w : ProductVertex t r) := emit w (.inl (coordinateFor two (syndrome w.1)))
  let toSecondary (w : ProductVertex t r) := emit w
    (.inl (coordinateFor two (syndrome w.1 + assignedSyndrome two (syndrome w.1))))
  have points {w : ProductVertex t r} (h : ¬markedBlock two w.2.1) : w ∈ domain := by
    simp [domain, unmarkedWords, h]
  have cover : edgeImages emit (leftBlockTest two) ⊆ domain.image toZero ∪ domain.image toSecondary := by
    intro ed member
    obtain ⟨w, i, hp, rfl⟩ := (mem_edgeImages _ _ _).1 member
    rcases i with i | i
    · obtain ⟨otherOut, adj⟩ := hp
      have forward {v : ProductVertex t r} (d : CodeCoordinate t)
          (s : Syndrome t)
          (goal : syndrome (cubeFlip v.1 d) = s) :
          emit v (.inl d) = emit v (.inl (coordinateFor two (syndrome v.1 + s))) := by
        have coord : syndrome v.1 + s = d.val := by
          rw [← goal]
          change syndrome v.1 + syndrome (flipCodeBit v.1 d) = d.val
          rw [syndrome_flip, sameSyndrome_cancel]
        rw [coord, coordinateFor_eq]
      rcases adj.2 with hz | hz | ha | ha
      · apply mem_union_left
        refine mem_image.mpr ⟨productFlip w (.inl i), points otherOut, ?_⟩
        rw [← reverse w (.inl i)]
        have x := forward (v := productFlip w (.inl i)) i 0
          (by change syndrome (cubeFlip (cubeFlip w.1 i) i) = 0; rwa [cubeFlip_twice])
        simpa [toZero] using x.symm
      · apply mem_union_left
        refine mem_image.mpr ⟨w, points otherOut, ?_⟩
        simpa [toZero] using (forward i 0 hz).symm
      · exact mem_union_right _ (mem_image.mpr ⟨w, points otherOut,
          (forward i _ ha.2).symm⟩)
      · apply mem_union_right
        refine mem_image.mpr ⟨productFlip w (.inl i), points otherOut, ?_⟩
        rw [← reverse w (.inl i)]
        apply Eq.symm
        apply forward (v := productFlip w (.inl i)) i
        change syndrome (cubeFlip (cubeFlip w.1 i) i) = _
        rw [cubeFlip_twice]
        exact ha.2
    · exact hp.elim
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  simpa only [domain, card_product, card_univ, two_mul, Nat.add_mul, Nat.mul_assoc] using bound

theorem initial_edge_cover {t r : ℕ} (two : 2 ≤ t)
    (w : ProductVertex t r) (i : ProductDirection t r) (allowed : productEdge two w i) :
    leftBlockTest two w i ∨ swapEdgeTest (leftBlockTest two) w i ∨
      leftParityTest two w i ∨ swapEdgeTest (leftParityTest two) w i := by
  rcases i with i | (i | i)
  · rcases allowed.2.2 with adj | h
    · have out : ¬markedBlock two w.2.1 := by
        intro hm
        rcases block_adj_has_marked_endpoint adj with hl | hl
        · exact allowed.1 ⟨hl, hm⟩
        · exact allowed.2.1 ⟨hl, hm⟩
      exact Or.inl ⟨out, adj⟩
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases allowed.2.2 with adj | h
    · have out : ¬markedBlock two w.1 := by
        intro hm
        rcases block_adj_has_marked_endpoint adj with hl | hl
        · exact allowed.1 ⟨hm, hl⟩
        · exact allowed.2.1 ⟨hm, hl⟩
      exact Or.inr (Or.inl ⟨out, adj⟩)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr allowed.2.2)

theorem reserve_edge_cover {t r : ℕ} (two : 2 ≤ t)
    (w : ProductVertex t r) (i : ProductDirection t r) (allowed : productReserved two w i) :
    leftDoubleTest two w i ∨ swapEdgeTest (leftDoubleTest two) w i ∨
      tailDoubleTest two w i ∨ leftSecondaryTest two w i ∨
      swapEdgeTest (leftSecondaryTest two) w i := by
  rcases i with i | (i | i)
  · rcases allowed with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases allowed with h | h | h
    · exact Or.inr (Or.inl (Or.inl ((doubleMarked_swap _ _).2 h)))
    · exact Or.inr (Or.inl (Or.inr (by
      change doubleMarked two (productFlip (swapBlocks w) (swapDirection (.inr (.inl i))))
      rw [← swapBlocks_flip]
      exact (doubleMarked_swap _ _).2 h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rcases allowed with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact h.elim


theorem card_left_double {t r : ℕ} {α : Type} [DecidableEq α]
    (two : 2 ≤ t) (emit : ProductVertex t r → ProductDirection t r → α)
    (reverse : ∀ w i, emit (productFlip w i) i = emit w i) :
    (edgeImages emit (leftDoubleTest two)).card ≤
      (markedWords two).card ^ 2 * Fintype.card (Fin r → Bool) * Fintype.card (CodeCoordinate t) := by
  classical
  let marked := markedWords two
  let domain : Finset (ProductVertex t r × CodeCoordinate t) :=
    (marked ×ˢ (marked ×ˢ univ)) ×ˢ univ
  let map : ProductVertex t r × CodeCoordinate t → α := fun a => emit a.1 (.inl a.2)
  have points {w : ProductVertex t r} (i : CodeCoordinate t) (h : doubleMarked two w) :
      (w, i) ∈ domain := by
    have first := h.1
    have second := h.2
    simp [domain, marked, markedWords, first, second]
  have cover : edgeImages emit (leftDoubleTest two) ⊆ domain.image map := by
    intro ed member
    obtain ⟨w, i, happ, rfl⟩ := (mem_edgeImages _ _ _).1 member
    rcases i with i | i
    · rcases happ with h | h
      · exact mem_image.mpr ⟨(w, i), points i h, rfl⟩
      · exact mem_image.mpr ⟨(productFlip w (.inl i), i), points i h, reverse w (.inl i)⟩
    · exact happ.elim
  simpa only [domain, card_product, card_univ, Nat.mul_assoc, pow_two] using
    (card_le_card cover).trans card_image_le

theorem card_tail_double {t r : ℕ} {α : Type} [DecidableEq α]
    (two : 2 ≤ t) (emit : ProductVertex t r → ProductDirection t r → α)
    (reverse : ∀ w i, emit (productFlip w i) i = emit w i) :
    2 * (edgeImages emit (tailDoubleTest two)).card ≤
      (markedWords two).card ^ 2 * Fintype.card (Fin r → Bool) * r := by
  classical
  let marked := markedWords two
  let fibre (i : Fin r) := univ.filter fun z : Fin r → Bool => z i = false
  let part (i : Fin r) := (marked ×ˢ (marked ×ˢ fibre i)).image
    (fun w : ProductVertex t r => emit w (.inr (.inr i)))
  have cover : edgeImages emit (tailDoubleTest two) ⊆ univ.biUnion part := by
    intro ed member
    obtain ⟨w, i, happ, rfl⟩ := (mem_edgeImages _ _ _).1 member
    rcases i with i | (i | i)
    · exact happ.elim
    · exact happ.elim
    · refine mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩
      have first : markedBlock two w.1 := happ.1
      have second : markedBlock two w.2.1 := happ.2
      cases bit : w.2.2 i
      · exact mem_image.mpr ⟨w, by simp [marked, markedWords, first, second, fibre, bit], rfl⟩
      · refine mem_image.mpr ⟨productFlip w (.inr (.inr i)), ?_, reverse w (.inr (.inr i))⟩
        simp [productFlip, marked, markedWords, first, second, fibre, cubeFlip_at, bit]
  apply (Nat.mul_le_mul_left 2 ((card_le_card cover).trans card_biUnion_le)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i : Fin r, (markedWords two).card ^ 2 * Fintype.card (Fin r → Bool) := by
      apply Finset.sum_le_sum
      intro i _
      have bound : (part i).card ≤ (markedWords two).card ^ 2 * (fibre i).card := by
        simpa only [part, card_product, marked, pow_two, Nat.mul_assoc] using
          (card_image_le : (part i).card ≤ (marked ×ˢ (marked ×ˢ fibre i)).card)
      have h := Nat.mul_le_mul_left ((markedWords two).card ^ 2) (false_bit_fibre_card i)
      exact (Nat.mul_le_mul_left 2 bound).trans (by simpa only [fibre, Nat.mul_left_comm] using h)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      change r * ((markedWords two).card ^ 2 * Fintype.card (Fin r → Bool)) = _
      ring

theorem card_left_secondary {t r : ℕ} {α : Type} [DecidableEq α]
    (two : 2 ≤ t) (emit : ProductVertex t r → ProductDirection t r → α)
    (reverse : ∀ w i, emit (productFlip w i) i = emit w i) :
    (edgeImages emit (leftSecondaryTest two)).card ≤
      Nat.card (ZeroSyndromeWords t) * Fintype.card (BinaryWord t) *
        Fintype.card (Fin r → Bool) := by
  classical
  let head := headSyndrome t two
  let diag := diagonalSyndrome t two
  let vertices : Finset (ProductVertex t r) :=
    (univ.filter fun w : BinaryWord t => syndrome w = head) ×ˢ univ
  let emitHead (w : ProductVertex t r) := emit w (.inl (coordinateFor two (head + diag)))
  have cover : edgeImages emit (leftSecondaryTest two) ⊆ vertices.image emitHead := by
    intro ed member
    obtain ⟨w, i, hp, rfl⟩ := (mem_edgeImages _ _ _).1 member
    rcases i with i | i
    · have first : secondaryCode two (syndrome w.1) := hp.1
      have second : secondaryCode two (syndrome (flipCodeBit w.1 i)) := hp.2
      have step := syndrome_flip w.1 i
      have distinct : syndrome w.1 ≠ syndrome (flipCodeBit w.1 i) := by
        intro same
        rw [← same] at step
        exact i.property (add_left_cancel (step.symm.trans (add_zero _).symm))
      have coords : head + diag = i.val := by
        have calcSum : syndrome w.1 + syndrome (flipCodeBit w.1 i) = i.val := by
          rw [step, sameSyndrome_cancel]
        rcases first.2 with head1 | diag1 <;> rcases second.2 with head2 | diag2
        · exact (distinct (head1.trans head2.symm)).elim
        · rw [head1, diag2] at calcSum
          exact calcSum
        · rw [diag1, head2, add_comm] at calcSum
          exact calcSum
        · exact (distinct (diag1.trans diag2.symm)).elim
      rcases first.2 with head1 | diag1
      · refine mem_image.mpr ⟨w, by simp [vertices, head, head1], ?_⟩
        simp [emitHead, coords, coordinateFor_eq]
      · have head2 := second.2.resolve_right (fun h => distinct (diag1.trans h.symm))
        refine mem_image.mpr ⟨productFlip w (.inl i), ?_, ?_⟩
        · change (cubeFlip w.1 i, w.2) ∈ vertices
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, head2⟩, mem_univ _⟩
        · simp [emitHead, coords, coordinateFor_eq, reverse]
    · exact hp.elim
  simpa only [vertices, card_product, card_univ, Fintype.card_prod, syndrome_fibre_card,
    Nat.mul_assoc] using (card_le_card cover).trans card_image_le


def restWord {t r : ℕ} (w : BinaryWord t × (Fin r → Bool)) : CodeCoordinate t ⊕ Fin r → Bool
  | .inl j => w.1 j
  | .inr j => w.2 j

theorem restParity_as_edgeParity {t r : ℕ} (w : ProductVertex t r)
    (i : CodeCoordinate t ⊕ Fin r) :
    restParity w i = edgeParity (restWord w.2) i := by
  unfold edgeParity
  rw [cubeParity_sum]
  rcases i with i | i
  · simp only [restParity, edgeParity]
    congr 2
    funext j
    change Function.update w.2.1 i false j =
      Function.update (restWord w.2) (.inl i) false (.inl j)
    simp [Function.update, restWord]
  · simp only [restParity, edgeParity]
    congr 2
    funext j
    change Function.update w.2.2 i false j =
      Function.update (restWord w.2) (.inr i) false (.inr j)
    simp [Function.update, restWord]

theorem restParity_along {t r : ℕ} (w : ProductVertex t r)
    (i : CodeCoordinate t ⊕ Fin r) :
    restParity (productFlip w (.inr i)) i = restParity w i := by
  rcases i with i | i <;> simp [restParity, productFlip, edgeParity_flip_along]

def selectedParity {t : ℕ} (w : BinaryWord t) : ZMod 2 :=
  if syndrome w = 0 then 0 else 1

theorem eligible_matches_parity {t : ℕ} {two : 2 ≤ t} {w : BinaryWord t} {p : ZMod 2}
    (h : eligibleCenter two w p) : p = selectedParity w := by
  rcases h with hz | hd
  · simpa [selectedParity, hz.1] using hz.2
  · simpa [selectedParity, hd.1.1] using hd.2

theorem card_left_parity {t r : ℕ} {α : Type} [DecidableEq α]
    (two : 2 ≤ t) (emit : ProductVertex t r → ProductDirection t r → α)
    (reverse : ∀ w i, emit (productFlip w i) i = emit w i) :
    4 * (edgeImages emit (leftParityTest two)).card ≤
      (markedWords two).card *
      Fintype.card ((CodeCoordinate t ⊕ Fin r) → Bool) * (Fintype.card (CodeCoordinate t) + r) := by
  classical
  let Rest := CodeCoordinate t ⊕ Fin r
  let fibre (x : BinaryWord t) (i : Rest) : Finset (Rest → Bool) :=
    univ.filter fun v => v i = false ∧ edgeParity v i = selectedParity x
  let part (xi : BinaryWord t × Rest) : Finset α := (fibre xi.1 xi.2).image
    (fun v => emit (xi.1, v ∘ Sum.inl, v ∘ Sum.inr) (.inr xi.2))
  let indices : Finset (BinaryWord t × Rest) := markedWords two ×ˢ univ
  have cover : edgeImages emit (leftParityTest two) ⊆ indices.biUnion part := by
    intro ed member
    obtain ⟨w, i, hp, rfl⟩ := (mem_edgeImages _ _ _).1 member
    rcases i with i | i
    · exact hp.elim
    · have marked := eligible_is_marked (show eligibleCenter two w.1 (restParity w i) from hp)
      have wParity := eligible_matches_parity (show eligibleCenter two w.1 (restParity w i) from hp)
      have emitAt {v : ProductVertex t r} (same : v.1 = w.1)
          (low : restWord v.2 i = false) (par : restParity v i = selectedParity w.1) :
          emit v (.inr i) ∈ part (w.1, i) := by
        refine mem_image.mpr ⟨restWord v.2, mem_filter.mpr ⟨mem_univ _, low, ?_⟩, ?_⟩
        · rwa [← restParity_as_edgeParity]
        · change emit (w.1, restWord v.2 ∘ Sum.inl, restWord v.2 ∘ Sum.inr) (.inr i) = _
          rw [← same]
          rfl
      refine mem_biUnion.mpr ⟨(w.1, i), by simp [indices, markedWords, marked], ?_⟩
      cases bit : restWord w.2 i
      · exact emitAt rfl bit wParity
      · have swapped : (productFlip w (.inr i)).1 = w.1 := by cases i <;> rfl
        have bit' : restWord (productFlip w (.inr i)).2 i = false := by
          cases i <;> simp [productFlip, restWord, cubeFlip_at] at bit ⊢ <;> exact bit
        have h := emitAt swapped bit' ((restParity_along w i).trans wParity)
        rwa [reverse] at h
  have big : 2 ≤ Fintype.card Rest := by
    have qBound : 4 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) two
    have mEq := card_codeCoordinate t
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  apply (Nat.mul_le_mul_left 4 ((card_le_card cover).trans card_biUnion_le)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _xi ∈ indices, Fintype.card (Rest → Bool) := by
      apply Finset.sum_le_sum
      intro xi _
      obtain ⟨j, distinct⟩ : ∃ j : Rest, xi.2 ≠ j := by
        let _ : Nontrivial Rest := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
        obtain ⟨j, ne⟩ := exists_ne xi.2
        exact ⟨j, ne.symm⟩
      have bound : (part xi).card ≤ (fibre xi.1 xi.2).card := card_image_le
      exact (Nat.mul_le_mul_left 4 bound).trans (edge_fibre_card xi.2 j distinct _)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      simp only [indices, card_product, card_univ, Rest, Fintype.card_sum, Fintype.card_fin]
      change ((markedWords two).card * (Fintype.card (CodeCoordinate t) + r)) * _ = _
      ring


theorem initial_edge_count {t r d : ℕ} (two : 2 ≤ t) (e : Fin d ≃ ProductDirection t r) :
    4 * (encodedGraph e (productEdge two)).card ≤
      16 * Fintype.card (BinaryWord t) * (unmarkedWords two).card * Fintype.card (Fin r → Bool) +
      2 * (markedWords two).card * Fintype.card (BinaryWord t) * Fintype.card (Fin r → Bool) *
        (Fintype.card (CodeCoordinate t) + r) := by
  classical
  let emit := encodedPair e
  let A := edgeImages emit (leftBlockTest two)
  let B := edgeImages emit (swapEdgeTest (leftBlockTest two))
  let C := edgeImages emit (leftParityTest two)
  let D := edgeImages emit (swapEdgeTest (leftParityTest two))
  have a := card_left_block two emit (encodedPair_reverse e)
  have b := card_left_block two (swapEmitter emit) (swapEmitter_reverse emit (encodedPair_reverse e))
  rw [← edgeImages_swap] at b
  have c := card_left_parity two emit (encodedPair_reverse e)
  have dd := card_left_parity two (swapEmitter emit) (swapEmitter_reverse emit (encodedPair_reverse e))
  rw [← edgeImages_swap] at dd
  rw [rest_card] at c dd
  have cover : encodedGraph e (productEdge two) ⊆ A ∪ (B ∪ (C ∪ D)) := by
    intro ed member
    change ed ∈ edgeImages emit (productEdge two) at member
    obtain ⟨w, i, hp, rfl⟩ := (mem_edgeImages _ _ _).1 member
    rcases initial_edge_cover two w i hp with test | test | test | test
    · exact mem_union_left _ ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩)
    · exact mem_union_right _ (mem_union_left _ ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _
        ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩)))
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _
        ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩)))
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)) _))
  change A.card ≤ _ at a
  change B.card ≤ _ at b
  change 4 * C.card ≤ _ at c
  change 4 * D.card ≤ _ at dd
  calc
    _ ≤ 4 * (A.card + (B.card + (C.card + D.card))) := Nat.mul_le_mul_left 4 h
    _ = 4 * A.card + 4 * B.card + (4 * C.card + 4 * D.card) := by ring
    _ ≤ _ := by
      have bound := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 a)
        (Nat.mul_le_mul_left 4 b)) (Nat.add_le_add c dd)
      convert bound using 1
      ring

theorem reserve_edge_count {t r d : ℕ} (two : 2 ≤ t) (e : Fin d ≃ ProductDirection t r) :
    4 * (encodedGraph e (productReserved two)).card ≤
      4 * (markedWords two).card ^ 2 * Fintype.card (Fin r → Bool) *
        (2 * Fintype.card (CodeCoordinate t)) +
      2 * (markedWords two).card ^ 2 * Fintype.card (Fin r → Bool) * r +
      8 * Nat.card (ZeroSyndromeWords t) * Fintype.card (BinaryWord t) *
        Fintype.card (Fin r → Bool) := by
  classical
  let emit := encodedPair e
  let A := edgeImages emit (leftDoubleTest two)
  let B := edgeImages emit (swapEdgeTest (leftDoubleTest two))
  let C := edgeImages emit (tailDoubleTest two)
  let D := edgeImages emit (leftSecondaryTest two)
  let E := edgeImages emit (swapEdgeTest (leftSecondaryTest two))
  have a := card_left_double two emit (encodedPair_reverse e)
  have b := card_left_double two (swapEmitter emit) (swapEmitter_reverse emit (encodedPair_reverse e))
  rw [← edgeImages_swap] at b
  have c := card_tail_double two emit (encodedPair_reverse e)
  have dd := card_left_secondary two emit (encodedPair_reverse e)
  have ee := card_left_secondary two (swapEmitter emit) (swapEmitter_reverse emit (encodedPair_reverse e))
  rw [← edgeImages_swap] at ee
  have cover : encodedGraph e (productReserved two) ⊆ A ∪ (B ∪ (C ∪ (D ∪ E))) := by
    intro ed member
    change ed ∈ edgeImages emit (productReserved two) at member
    obtain ⟨w, i, hp, rfl⟩ := (mem_edgeImages _ _ _).1 member
    rcases reserve_edge_cover two w i hp with test | test | test | test | test
    all_goals simp only [mem_union]
    · exact Or.inl ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩)
    · exact Or.inr (Or.inl ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((mem_edgeImages _ _ _).2 ⟨w, i, test, rfl⟩))))
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _)) _)) _))
  change A.card ≤ _ at a
  change B.card ≤ _ at b
  change 2 * C.card ≤ _ at c
  change D.card ≤ _ at dd
  change E.card ≤ _ at ee
  calc
    _ ≤ 4 * (A.card + (B.card + (C.card + (D.card + E.card)))) := Nat.mul_le_mul_left 4 h
    _ = (4 * A.card + 4 * B.card) + 2 * (2 * C.card) + (4 * D.card + 4 * E.card) := by ring
    _ ≤ _ := by
      have bound := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 a)
        (Nat.mul_le_mul_left 4 b)) (Nat.mul_le_mul_left 2 c))
        (Nat.add_le_add (Nat.mul_le_mul_left 4 dd) (Nat.mul_le_mul_left 4 ee))
      convert bound using 1
      ring
