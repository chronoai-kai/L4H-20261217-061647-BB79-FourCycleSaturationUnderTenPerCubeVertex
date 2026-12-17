import CubeGeometry
import HammingCode

abbrev ProductVertex (t r : ℕ) := BinaryWord t × BinaryWord t × (Fin r → Bool)
abbrev ProductDirection (t r : ℕ) := CodeCoordinate t ⊕ (CodeCoordinate t ⊕ Fin r)

def productFlip {t r : ℕ} (w : ProductVertex t r) : ProductDirection t r → ProductVertex t r
  | .inl i => (cubeFlip w.1 i, w.2)
  | .inr (.inl i) => (w.1, cubeFlip w.2.1 i, w.2.2)
  | .inr (.inr i) => (w.1, w.2.1, cubeFlip w.2.2 i)

def eligibleCenter {t : ℕ} (two : 2 ≤ t) (w : BinaryWord t) (p : ZMod 2) : Prop :=
  (syndrome w = 0 ∧ p = 0) ∨ (secondaryCode two (syndrome w) ∧ p = 1)

theorem eligible_is_marked {t : ℕ} {two : 2 ≤ t} {w : BinaryWord t} {p : ZMod 2}
    (h : eligibleCenter two w p) : markedBlock two w := by
  rcases h with hz | hd
  · exact Or.inl hz.1
  · exact Or.inr hd.1

theorem exactly_one_center_parity {t : ℕ} {two : 2 ≤ t} {w : BinaryWord t} {p : ZMod 2}
    (h : markedBlock two w) (miss : ¬ eligibleCenter two w p) :
    ∃ v, blockAdj two w v ∧ eligibleCenter two v p := by
  obtain ⟨v, hv, zeroOrSecondary⟩ := block_cross_center h
  have parityCases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases parityCases p with hp | hp <;> rcases zeroOrSecondary with hz | hd
  · exact (miss (Or.inl ⟨hz.1, hp⟩)).elim
  · exact ⟨v, hv, Or.inl ⟨hd.2, hp⟩⟩
  · exact ⟨v, hv, Or.inr ⟨hz.2, hp⟩⟩
  · exact (miss (Or.inr ⟨hd.1, hp⟩)).elim

theorem find_center_for_parity {t : ℕ} {two : 2 ≤ t} {w : BinaryWord t} {p : ZMod 2}
    (h : ¬ eligibleCenter two w p) :
    ∃ v, blockAdj two w v ∧ eligibleCenter two v p := by
  by_cases marked : markedBlock two w
  · exact exactly_one_center_parity marked h
  have parityCases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases parityCases p with hp | hp
  · obtain ⟨v, hv, adj⟩ := zero_code_dominates two w (fun h => marked (Or.inl h))
    exact ⟨v, adj, Or.inl ⟨hv, hp⟩⟩
  · obtain ⟨v, hv, adj⟩ := secondary_code_dominates two w (fun h => marked (Or.inr h))
    exact ⟨v, adj, Or.inr ⟨hv, hp⟩⟩

def doubleMarked {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r) : Prop :=
  markedBlock two w.1 ∧ markedBlock two w.2.1

def productCandidate {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r) :
    ProductDirection t r → Prop
  | .inl i =>
    blockAdj two w.1 (cubeFlip w.1 i) ∨
      eligibleCenter two w.2.1 (edgeParity w.1 i + cubeParity w.2.2)
  | .inr (.inl i) =>
    blockAdj two w.2.1 (cubeFlip w.2.1 i) ∨
      eligibleCenter two w.1 (edgeParity w.2.1 i + cubeParity w.2.2)
  | .inr (.inr i) =>
    eligibleCenter two w.1 (cubeParity w.2.1 + edgeParity w.2.2 i) ∨
      eligibleCenter two w.2.1 (cubeParity w.1 + edgeParity w.2.2 i)

def productEdge {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r)
    (i : ProductDirection t r) : Prop :=
  ¬ doubleMarked two w ∧ ¬ doubleMarked two (productFlip w i) ∧ productCandidate two w i

def productReserved {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r)
    (i : ProductDirection t r) : Prop :=
  doubleMarked two w ∨ doubleMarked two (productFlip w i) ∨
    match i with
    | .inl j => secondaryCode two (syndrome w.1) ∧
        secondaryCode two (syndrome (cubeFlip w.1 j))
    | .inr (.inl j) => secondaryCode two (syndrome w.2.1) ∧
        secondaryCode two (syndrome (cubeFlip w.2.1 j))
    | .inr (.inr _) => False

theorem productFlip_twice {t r : ℕ} (w : ProductVertex t r) (i : ProductDirection t r) :
    productFlip (productFlip w i) i = w := by
  rcases i with i | i
  · simp [productFlip, cubeFlip_twice]
  · rcases i with i | i <;> simp [productFlip, cubeFlip_twice]

theorem productFlip_comm {t r : ℕ} (w : ProductVertex t r) (i j : ProductDirection t r) :
    productFlip (productFlip w i) j = productFlip (productFlip w j) i := by
  rcases i with i | i
  · rcases j with j | j
    · simp [productFlip, cubeFlip_comm]
    · rcases j <;> rfl
  · rcases i with i | i <;> rcases j with j | j
    · rfl
    · rcases j with j | j
      · simp [productFlip, cubeFlip_comm]
      · rfl
    · rfl
    · rcases j with j | j
      · rfl
      · simp [productFlip, cubeFlip_comm]

theorem productEdge_reverse {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : ProductDirection t r} (h : productEdge two w i) :
    productEdge two (productFlip w i) i := by
  refine ⟨h.2.1, by simpa [productFlip_twice] using h.1, ?_⟩
  rcases i with i | i
  · change blockAdj two (cubeFlip w.1 i) (cubeFlip (cubeFlip w.1 i) i) ∨
        eligibleCenter two w.2.1 (edgeParity (cubeFlip w.1 i) i + cubeParity w.2.2)
    rw [cubeFlip_twice, edgeParity_flip_along]
    exact h.2.2.imp blockAdj_symm id
  · rcases i with i | i
    · change blockAdj two (cubeFlip w.2.1 i) (cubeFlip (cubeFlip w.2.1 i) i) ∨
          eligibleCenter two w.1 (edgeParity (cubeFlip w.2.1 i) i + cubeParity w.2.2)
      rw [cubeFlip_twice, edgeParity_flip_along]
      exact h.2.2.imp blockAdj_symm id
    · simpa [productCandidate, productFlip, edgeParity_flip_along] using h.2.2

def swapBlocks {t r : ℕ} (w : ProductVertex t r) : ProductVertex t r :=
  (w.2.1, w.1, w.2.2)

def swapDirection {t r : ℕ} : ProductDirection t r → ProductDirection t r
  | .inl i => .inr (.inl i)
  | .inr (.inl i) => .inl i
  | .inr (.inr i) => .inr (.inr i)

theorem swapBlocks_twice {t r : ℕ} (w : ProductVertex t r) :
    swapBlocks (swapBlocks w) = w := rfl

theorem swapDirection_twice {t r : ℕ} (i : ProductDirection t r) :
    swapDirection (swapDirection i) = i := by
  rcases i with i | i
  · rfl
  · rcases i <;> rfl

theorem swapBlocks_flip {t r : ℕ} (w : ProductVertex t r) (i : ProductDirection t r) :
    swapBlocks (productFlip w i) = productFlip (swapBlocks w) (swapDirection i) := by
  rcases i with i | i
  · rfl
  · rcases i <;> rfl

theorem doubleMarked_swap {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r) :
    doubleMarked two (swapBlocks w) ↔ doubleMarked two w := and_comm

theorem productEdge_swap {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r)
    (i : ProductDirection t r) :
    productEdge two (swapBlocks w) (swapDirection i) ↔ productEdge two w i := by
  unfold productEdge
  rw [← swapBlocks_flip, doubleMarked_swap, doubleMarked_swap]
  rcases i with i | i
  · rfl
  · rcases i with i | i
    · rfl
    · simp only [swapDirection, productCandidate, swapBlocks, or_comm]

theorem productReserved_swap {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r)
    (i : ProductDirection t r) :
    productReserved two (swapBlocks w) (swapDirection i) ↔ productReserved two w i := by
  unfold productReserved
  rw [← swapBlocks_flip, doubleMarked_swap, doubleMarked_swap]
  rcases i with i | i
  · rfl
  · rcases i <;> rfl


def closesProductSquare {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r)
    (i : ProductDirection t r) : Prop :=
  ∃ j, j ≠ i ∧ productEdge two w j ∧
    productEdge two (productFlip w i) j ∧ productEdge two (productFlip w j) i

theorem closesProductSquare_reverse {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : ProductDirection t r} (h : closesProductSquare two (productFlip w i) i) :
    closesProductSquare two w i := by
  obtain ⟨j, different, atUpper, atLower, parallel⟩ := h
  rw [productFlip_twice] at atLower
  rw [productFlip_comm w i j] at parallel
  have reversed := productEdge_reverse parallel
  rw [productFlip_twice] at reversed
  exact ⟨j, different, atLower, atUpper, reversed⟩

theorem productReserved_reverse {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r)
    (i : ProductDirection t r) :
    productReserved two (productFlip w i) i ↔ productReserved two w i := by
  unfold productReserved
  rw [productFlip_twice]
  rcases i with i | i
  · simp only [productFlip, cubeFlip_twice]
    tauto
  · rcases i with i | i
    · simp only [productFlip, cubeFlip_twice]
      tauto
    · tauto

theorem closesProductSquare_swap {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : ProductDirection t r} (h : closesProductSquare two (swapBlocks w) (swapDirection i)) :
    closesProductSquare two w i := by
  obtain ⟨j, different, first, second, third⟩ := h
  let k : ProductDirection t r := swapDirection j
  have hk : swapDirection k = j := swapDirection_twice j
  rw [← hk] at different first second third
  refine ⟨k, fun h => different (congrArg swapDirection h), (productEdge_swap _ _ _).1 first, ?_, ?_⟩
  · rw [← swapBlocks_flip] at second
    exact (productEdge_swap _ _ _).1 second
  · rw [← swapBlocks_flip] at third
    exact (productEdge_swap _ _ _).1 third

private theorem left_block_edge {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : CodeCoordinate t} (right : ¬ markedBlock two w.2.1)
    (adjacent : blockAdj two w.1 (cubeFlip w.1 i)) :
    productEdge two w (.inl i) :=
  ⟨fun h => right h.2, fun h => right h.2, Or.inl adjacent⟩

private theorem right_block_edge {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : CodeCoordinate t} (left : ¬ markedBlock two w.1)
    (adjacent : blockAdj two w.2.1 (cubeFlip w.2.1 i)) :
    productEdge two w (.inr (.inl i)) :=
  ⟨fun h => left h.1, fun h => left h.1, Or.inl adjacent⟩

private theorem left_closes_at_center {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : CodeCoordinate t} (marked : markedBlock two w.1)
    (outside : ¬ markedBlock two (cubeFlip w.1 i))
    (right : ¬ markedBlock two w.2.1)
    (missing : ¬ productEdge two w (.inl i)) :
    closesProductSquare two w (.inl i) := by
  obtain ⟨j, different, first, second, third⟩ :=
    block_closes_missing_at_center (i := i) rfl marked outside
      (fun adj => missing (left_block_edge right adj))
  have third' : blockAdj two (cubeFlip w.1 j) (cubeFlip (cubeFlip w.1 j) i) := by
    rw [cubeFlip_comm w.1 j i]
    exact third
  exact ⟨.inl j, fun h => different (Sum.inl.inj h),
    left_block_edge right first, left_block_edge right second, left_block_edge right third'⟩

private theorem left_closes_between_unmarked {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : CodeCoordinate t} (lowerOut : ¬ markedBlock two w.1)
    (upperOut : ¬ markedBlock two (cubeFlip w.1 i))
    (missing : ¬ productEdge two w (.inl i)) :
    closesProductSquare two w (.inl i) := by
  let p := edgeParity w.1 i + cubeParity w.2.2
  have ineligible : ¬ eligibleCenter two w.2.1 p := fun h =>
    missing ⟨fun h => lowerOut h.1, fun h => upperOut h.1, Or.inr h⟩
  obtain ⟨v, adj, eligible⟩ := find_center_for_parity ineligible
  obtain ⟨j, hj⟩ := adj.1
  change cubeFlip w.2.1 j = v at hj
  subst v
  exact ⟨.inr (.inl j), by simp, right_block_edge lowerOut adj,
    right_block_edge upperOut adj,
    ⟨fun h => lowerOut h.1, fun h => upperOut h.1, Or.inr eligible⟩⟩

theorem left_product_edge_covered {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : CodeCoordinate t} (missing : ¬ productEdge two w (.inl i))
    (outsideReserve : ¬ productReserved two w (.inl i)) :
    closesProductSquare two w (.inl i) := by
  have noDoubleLower : ¬ doubleMarked two w := fun h => outsideReserve (Or.inl h)
  have noDoubleUpper : ¬ doubleMarked two (productFlip w (.inl i)) := fun h =>
    outsideReserve (Or.inr (Or.inl h))
  by_cases lower : markedBlock two w.1
  · have right : ¬ markedBlock two w.2.1 := fun h => noDoubleLower ⟨lower, h⟩
    by_cases upper : markedBlock two (cubeFlip w.1 i)
    · have zero : syndrome w.1 = 0 ∨ syndrome (cubeFlip w.1 i) = 0 := by
        rcases lower with hl | hl
        · exact Or.inl hl
        · rcases upper with hu | hu
          · exact Or.inr hu
          · exact (outsideReserve (Or.inr (Or.inr ⟨hl, hu⟩))).elim
      exact (missing (left_block_edge right ⟨⟨i, rfl⟩,
        zero.imp_right Or.inl⟩)).elim
    · exact left_closes_at_center lower upper right missing
  · by_cases upper : markedBlock two (cubeFlip w.1 i)
    · have reversedMissing : ¬ productEdge two (productFlip w (.inl i)) (.inl i) := by
        intro h
        have reversed := productEdge_reverse h
        rw [productFlip_twice] at reversed
        exact missing reversed
      have reversedOutside : ¬ markedBlock two
          (cubeFlip (productFlip w (.inl i)).1 i) := by
        simpa [productFlip, cubeFlip_twice] using lower
      have right : ¬ markedBlock two w.2.1 := fun h => noDoubleUpper ⟨upper, h⟩
      exact closesProductSquare_reverse (left_closes_at_center upper reversedOutside right reversedMissing)
    · exact left_closes_between_unmarked lower upper missing

private theorem tail_closes_using_right {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : Fin r} (left : ¬ markedBlock two w.1)
    (missing : ¬ productEdge two w (.inr (.inr i))) :
    closesProductSquare two w (.inr (.inr i)) := by
  let p := cubeParity w.1 + edgeParity w.2.2 i
  have ineligible : ¬ eligibleCenter two w.2.1 p := fun h =>
    missing ⟨fun h => left h.1, fun h => left h.1, Or.inr h⟩
  obtain ⟨v, adj, eligible⟩ := find_center_for_parity ineligible
  obtain ⟨j, hj⟩ := adj.1
  change cubeFlip w.2.1 j = v at hj
  subst v
  exact ⟨.inr (.inl j), by simp, right_block_edge left adj, right_block_edge left adj,
    ⟨fun h => left h.1, fun h => left h.1, Or.inr eligible⟩⟩

theorem product_edge_covered {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : ProductDirection t r} (missing : ¬ productEdge two w i)
    (outsideReserve : ¬ productReserved two w i) : closesProductSquare two w i := by
  rcases i with j | (j | j)
  · exact left_product_edge_covered missing outsideReserve
  · apply closesProductSquare_swap
    exact left_product_edge_covered (fun h => missing ((productEdge_swap _ _ _).1 h))
      (fun h => outsideReserve ((productReserved_swap _ _ _).1 h))
  · by_cases left : markedBlock two w.1
    · have right : ¬ markedBlock two w.2.1 := fun h => outsideReserve (Or.inl ⟨left, h⟩)
      apply closesProductSquare_swap
      exact tail_closes_using_right right (fun h => missing ((productEdge_swap _ _ _).1 h))
    · exact tail_closes_using_right left missing


def productRectangle {t r : ℕ} (two : 2 ≤ t) (w : ProductVertex t r)
    (i j : ProductDirection t r) : Prop :=
  productEdge two w i ∧ productEdge two w j ∧
    productEdge two (productFlip w i) j ∧ productEdge two (productFlip w j) i

theorem productRectangle_symm {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i j : ProductDirection t r} (h : productRectangle two w i j) :
    productRectangle two w j i :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem productRectangle_rebase {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i j : ProductDirection t r} (h : productRectangle two w i j) :
    productRectangle two (productFlip w i) i j := by
  refine ⟨productEdge_reverse h.1, h.2.2.1, ?_, ?_⟩
  · rw [productFlip_twice]
    exact h.2.1
  · rw [productFlip_comm]
    exact productEdge_reverse h.2.2.2

theorem productRectangle_swap {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i j : ProductDirection t r} (h : productRectangle two w i j) :
    productRectangle two (swapBlocks w) (swapDirection i) (swapDirection j) := by
  refine ⟨(productEdge_swap _ _ _).2 h.1, (productEdge_swap _ _ _).2 h.2.1, ?_, ?_⟩
  · rw [← swapBlocks_flip]
    exact (productEdge_swap _ _ _).2 h.2.2.1
  · rw [← swapBlocks_flip]
    exact (productEdge_swap _ _ _).2 h.2.2.2

private theorem productEdge_marked {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i : ProductDirection t r} (h : productEdge two w i) :
    (markedBlock two w.1 ∨ markedBlock two w.2.1) ∨
      (markedBlock two (productFlip w i).1 ∨ markedBlock two (productFlip w i).2.1) := by
  have candidate := h.2.2
  rcases i with j | (j | j)
  · rcases candidate with adj | selected
    · have endpoints := block_adj_has_marked_endpoint adj
      simp only [productFlip]
      tauto
    · exact Or.inl (Or.inr (eligible_is_marked selected))
  · rcases candidate with adj | selected
    · have endpoints := block_adj_has_marked_endpoint adj
      simp only [productFlip]
      tauto
    · exact Or.inl (Or.inl (eligible_is_marked selected))
  · exact Or.inl (candidate.imp eligible_is_marked eligible_is_marked)

private theorem eligible_adjacent_impossible {t : ℕ} {two : 2 ≤ t} {u v : BinaryWord t}
    {p : ZMod 2} (first : eligibleCenter two u p) (second : eligibleCenter two v p)
    (adj : blockAdj two u v) : False := by
  rcases first with hz | hd <;> rcases second with kz | kd
  · exact zero_code_no_adjacent hz.1 kz.1 adj
  · exact (by decide : (0 : ZMod 2) ≠ 1) (hz.2.symm.trans kd.2)
  · exact (by decide : (0 : ZMod 2) ≠ 1) (kz.2.symm.trans hd.2)
  · exact secondaries_cannot_be_adjacent hd.1 kd.1 adj

private theorem eligible_opposite_parity_impossible {t : ℕ} {two : 2 ≤ t} {u : BinaryWord t}
    {p : ZMod 2} (first : eligibleCenter two u p) (second : eligibleCenter two u (p + 1)) :
    False := by
  rcases first with hz | hd <;> rcases second with kz | kd
  · rw [hz.2, zero_add] at kz
    exact (by decide : (1 : ZMod 2) ≠ 0) kz.2
  · exact kd.1.1 hz.1
  · exact hd.1.1 kz.1
  · have bad := kd.2
    rw [hd.2, show (1 : ZMod 2) + 1 = 0 by decide] at bad
    exact (by decide : (0 : ZMod 2) ≠ 1) bad

def restParity {t r : ℕ} (w : ProductVertex t r) :
    CodeCoordinate t ⊕ Fin r → ZMod 2
  | .inl j => edgeParity w.2.1 j + cubeParity w.2.2
  | .inr j => cubeParity w.2.1 + edgeParity w.2.2 j

private theorem restParity_flip_across {t r : ℕ} (w : ProductVertex t r)
    {i j : CodeCoordinate t ⊕ Fin r} (different : i ≠ j) :
    restParity (productFlip w (.inr i)) j = restParity w j + 1 := by
  rcases i with i | i <;> rcases j with j | j
  · have h : j ≠ i := fun same => different (congrArg Sum.inl same.symm)
    simp [restParity, productFlip, edgeParity_flip_across _ h, add_right_comm]
  · simp [restParity, productFlip, cubeParity_flip, add_right_comm]
  · simp [restParity, productFlip, cubeParity_flip, add_assoc]
  · have h : j ≠ i := fun same => different (congrArg Sum.inr same.symm)
    simp [restParity, productFlip, edgeParity_flip_across _ h, add_assoc]

private theorem restEdge_selects_left {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    (i : CodeCoordinate t ⊕ Fin r) (right : ¬ markedBlock two w.2.1)
    (rightNext : ¬ markedBlock two (productFlip w (.inr i)).2.1) (edge : productEdge two w (.inr i)) :
    eligibleCenter two w.1 (restParity w i) := by
  rcases i with i | i
  · exact edge.2.2.resolve_left (fun h => (block_adj_has_marked_endpoint h).elim right rightNext)
  · exact edge.2.2.resolve_right (fun h => right (eligible_is_marked h))

private theorem productRectangle_no_square_left {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i j : ProductDirection t r} (different : i ≠ j) (left : markedBlock two w.1)
    (square : productRectangle two w i j) : False := by
  have right : ¬ markedBlock two w.2.1 := fun h => square.1.1 ⟨left, h⟩
  have mixed : ∀ (a : CodeCoordinate t) (b : CodeCoordinate t ⊕ Fin r),
      productRectangle two w (.inl a) (.inr b) → False := by
    intro a b square
    have newRight : ¬ markedBlock two (productFlip w (.inr b)).2.1 :=
      fun h => square.2.1.2.1 ⟨by cases b <;> exact left, h⟩
    have first := restEdge_selects_left b right newRight square.2.1
    have upperRight : ¬ markedBlock two (productFlip (productFlip w (.inl a)) (.inr b)).2.1 := by
      rw [productFlip_comm]
      exact newRight
    have second := restEdge_selects_left (w := productFlip w (.inl a)) b right upperRight square.2.2.1
    have horizontal : blockAdj two w.1 (cubeFlip w.1 a) :=
      square.1.2.2.resolve_right (fun h => right (eligible_is_marked h))
    exact eligible_adjacent_impossible first second horizontal
  rcases i with i | i <;> rcases j with j | j
  · have h : i ≠ j := fun same => different (congrArg Sum.inl same)
    have blockEdges : ∀ {x : ProductVertex t r} {a : CodeCoordinate t},
        ¬ markedBlock two x.2.1 → productEdge two x (.inl a) →
        blockAdj two x.1 (cubeFlip x.1 a) :=
      fun h edge => edge.2.2.resolve_right (fun center => h (eligible_is_marked center))
    have ac : w.1 ≠ cubeFlip (cubeFlip w.1 i) j := by
      intro same
      have eqFlips : cubeFlip w.1 j = cubeFlip w.1 i :=
        (congrArg (fun u => cubeFlip u j) same).trans (cubeFlip_twice _ _)
      exact h (cubeFlip_injective_coord _ eqFlips.symm)
    have bd : cubeFlip w.1 i ≠ cubeFlip w.1 j :=
      fun same => h (cubeFlip_injective_coord _ same)
    apply block_adj_no_four_cycle ac bd (blockEdges right square.1)
      (blockEdges (x := productFlip w (.inl i)) right square.2.2.1) _
      (blockAdj_symm (blockEdges right square.2.1))
    rw [cubeFlip_comm]
    exact blockAdj_symm (blockEdges (x := productFlip w (.inl j)) right square.2.2.2)
  · exact mixed i j square
  · exact mixed j i (productRectangle_symm square)
  · have h : i ≠ j := fun same => different (congrArg Sum.inr same)
    have markedI : markedBlock two (productFlip w (.inr i)).1 := by cases i <;> exact left
    have markedJ : markedBlock two (productFlip w (.inr j)).1 := by cases j <;> exact left
    have markedBoth : markedBlock two (productFlip (productFlip w (.inr i)) (.inr j)).1 := by
      cases j <;> exact markedI
    have iRight : ¬ markedBlock two (productFlip w (.inr i)).2.1 :=
      fun h => square.1.2.1 ⟨markedI, h⟩
    have jRight : ¬ markedBlock two (productFlip w (.inr j)).2.1 :=
      fun h => square.2.1.2.1 ⟨markedJ, h⟩
    have bothRight :
        ¬ markedBlock two (productFlip (productFlip w (.inr i)) (.inr j)).2.1 :=
      fun h => square.2.2.1.2.1 ⟨markedBoth, h⟩
    have first := restEdge_selects_left j right jRight square.2.1
    have second := restEdge_selects_left j iRight bothRight square.2.2.1
    rw [restParity_flip_across w h] at second
    apply eligible_opposite_parity_impossible first
    cases i <;> exact second

theorem product_no_square {t r : ℕ} {two : 2 ≤ t} {w : ProductVertex t r}
    {i j : ProductDirection t r} (different : i ≠ j) (square : productRectangle two w i j) : False := by
  have atMarked : ∀ {x : ProductVertex t r}, productRectangle two x i j →
      markedBlock two x.1 ∨ markedBlock two x.2.1 → False := by
    intro x square marked
    rcases marked with left | right
    · exact productRectangle_no_square_left different left square
    · apply productRectangle_no_square_left _ (w := swapBlocks x) (i := swapDirection i)
        (j := swapDirection j) right (productRectangle_swap square)
      intro same
      exact different (by simpa only [swapDirection_twice] using congrArg swapDirection same)
  rcases productEdge_marked square.1 with marked | marked
  · exact atMarked square marked
  · exact atMarked (productRectangle_rebase square) marked
