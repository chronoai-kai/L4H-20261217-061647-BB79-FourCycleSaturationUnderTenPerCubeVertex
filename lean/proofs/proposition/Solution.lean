import Target
import ProductCounting
import EdgeBound

open scoped BigOperators

theorem choose_hamming_blocks (d : ℕ) (large : 14 ≤ d) :
    ∃ t r : ℕ, 3 ≤ t ∧ r < 2 * 2 ^ t ∧ d = 2 * (2 ^ t - 1) + r := by
  let n := Nat.log 2 (d + 2)
  let t := n - 1
  have hlarge : 4 ≤ n := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2 ^ 4 ≤ d + 2 by omega)
  have nEq : n = t + 1 := by omega
  have lo : 2 ^ n ≤ d + 2 := Nat.pow_log_le_self 2 (by omega)
  have hi : d + 2 < 2 ^ n.succ := Nat.lt_pow_succ_log_self (by decide) _
  rw [nEq, pow_succ] at lo
  rw [Nat.succ_eq_add_one, nEq, pow_succ, pow_succ] at hi
  have hpow : 0 < 2 ^ t := by positivity
  refine ⟨t, d - 2 * (2 ^ t - 1), by omega, ?_, ?_⟩ <;> omega

theorem square_saturation_in_large_dimension (d : ℕ) (large : 14 ≤ d) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2 ^ d := by
  obtain ⟨t, r, big, tail, dimensions⟩ := choose_hamming_blocks d large
  let two : 2 ≤ t := by omega
  let q := 2 ^ t
  let m := Fintype.card (CodeCoordinate t)
  let z := Nat.card (ZeroSyndromeWords t)
  let h := Fintype.card (Fin r → Bool)
  have mq : m + 1 = q := card_codeCoordinate t
  have qr : 8 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) big
  have tbound : r < 2 * q := tail
  have dim : d = 2 * m + r := by
    change d = 2 * (q - 1) + r at dimensions
    omega
  have dirCard : Fintype.card (ProductDirection t r) = d := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    change m + (m + r) = d
    omega
  let e : Fin d ≃ ProductDirection t r :=
    Fintype.equivOfCardEq ((Fintype.card_fin d).trans dirCard.symm)
  have wEq : Fintype.card (BinaryWord t) = z * q := by
    rw [← Nat.card_eq_fintype_card]
    exact (card_perfect_hamming_code t).symm
  have mEq : (markedWords two).card = 3 * z := card_markedWords two
  have uEq : (unmarkedWords two).card = z * (q - 3) := card_unmarkedWords two
  have cubeCard : 2 ^ d = z ^ 2 * h * q ^ 2 := by
    have count := Fintype.card_congr (productEncoding e)
    change Fintype.card (BinaryWord t × BinaryWord t × (Fin r → Bool)) =
      Fintype.card (Fin d → Bool) at count
    rw [Fintype.card_prod, Fintype.card_prod, wEq] at count
    have wordCard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
    rw [wordCard] at count
    change (z * q) * (z * q * h) = 2 ^ d at count
    rw [← count]
    ring
  have zPos : 0 < z := by
    have : 0 < Fintype.card (BinaryWord t) := Fintype.card_pos
    rw [wEq] at this
    exact Nat.pos_of_mul_pos_right this
  have hPos : 0 < h := Fintype.card_pos
  obtain ⟨F, sat, finalBound⟩ := extend_encoded_product e two
  have a := initial_edge_count two e
  have b := reserve_edge_count two e
  rw [mEq, uEq, wEq] at a
  rw [mEq, wEq] at b
  let budget : ℕ :=
    6 * q * (m + r) + 16 * q * (q - 3) + 8 * q + 36 * (2 * m) + 18 * r
  have budgetLt : budget < 40 * q ^ 2 := by
    have budgetRational := two_coset_edge_budget q m r qr mq tbound
    have geThree : 3 ≤ q := by omega
    have castBudget : (budget : ℚ) =
        6 * q * (m + r) + 16 * q * ((q : ℚ) - 3) + 8 * q + 36 * (2 * m) + 18 * r := by
      dsimp only [budget]
      push_cast [Nat.cast_sub geThree]
      ring
    rw [← castBudget] at budgetRational
    exact_mod_cast budgetRational
  refine ⟨F, sat, ?_⟩
  have edgeBound : 4 * F.card ≤ z ^ 2 * h * budget := by
    calc
      _ ≤ 4 * ((encodedGraph e (productEdge two)).card +
          (encodedGraph e (productReserved two)).card) := Nat.mul_le_mul_left 4 finalBound
      _ = 4 * (encodedGraph e (productEdge two)).card +
          4 * (encodedGraph e (productReserved two)).card := by ring
      _ ≤ _ := by
        have sum := Nat.add_le_add a b
        change _ ≤
          16 * (z * q) * (z * (q - 3)) * h + 2 * (3 * z) * (z * q) * h * (m + r) +
            (4 * (3 * z) ^ 2 * h * (2 * m) + 2 * (3 * z) ^ 2 * h * r + 8 * z * (z * q) * h) at sum
        convert sum using 1
        dsimp only [budget]
        ring
  have result := edgeBound.trans_lt (Nat.mul_lt_mul_of_pos_left budgetLt
    (show 0 < z ^ 2 * h by positivity))
  rw [show z ^ 2 * h * (40 * q ^ 2) = 4 * (10 * (z ^ 2 * h * q ^ 2)) by ring,
    ← cubeCard] at result
  omega

theorem square_saturation_under_twenty_for_small_dimension (d : ℕ) (small : d < 20) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2 ^ d := by
  classical
  let part (i : Fin d) := (Finset.univ.filter fun w : V600 d => w i = false).image
    (fun w => ({w, cubeFlip w i} : Finset (V600 d)))
  have cover : cube600 d ⊆ Finset.univ.biUnion part := by
    intro ed member
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp member
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, hi⟩ := (cube600_pair_iff_flip a b).1 member
    subst b
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    cases h : a i
    · exact Finset.mem_image.mpr ⟨a, by simp [h], rfl⟩
    · refine Finset.mem_image.mpr ⟨cubeFlip a i, by simp [cubeFlip_at, h], ?_⟩
      rw [cubeFlip_twice, Finset.pair_comm]
  have twice : 2 * (cube600 d).card ≤ d * 2 ^ d := by
    have bound := (Finset.card_le_card cover).trans Finset.card_biUnion_le
    apply (Nat.mul_le_mul_left 2 bound).trans
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin d, 2 ^ d := by
        apply Finset.sum_le_sum
        intro i _
        apply (Nat.mul_le_mul_left 2 (Finset.card_image_le : (part i).card ≤ _)).trans
        simpa [V600] using false_bit_fibre_card i
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
  have avoids : ∀ c ∈ cycles600 d 4, ¬ c ⊆ (∅ : G600 d) := by
    intro c membership sub
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp membership
    exact Finset.notMem_empty _ (sub (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
  obtain ⟨G, sat, _, _⟩ :=
    complete_saturation_within_reserved_edges (cube600 d) ∅ (cube600 d) (cycles600 d 4)
      (Finset.empty_subset _) Finset.Subset.rfl avoids (fun _ he _ missing => (missing he).elim)
  refine ⟨G, sat, ?_⟩
  have bound := (Nat.mul_le_mul_left 2 (Finset.card_le_card sat.1)).trans twice
  have strict := Nat.mul_lt_mul_of_pos_right small (show 0 < 2 ^ d by positivity)
  have done := bound.trans_lt strict
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro d _
  by_cases large : 14 ≤ d
  · exact square_saturation_in_large_dimension d large
  · exact square_saturation_under_twenty_for_small_dimension d (by omega)
