import ProductConstruction
import SaturationExtension

open Finset

def productWord {t r : ℕ} (w : ProductVertex t r) : ProductDirection t r → Bool
  | .inl i => w.1 i
  | .inr (.inl i) => w.2.1 i
  | .inr (.inr i) => w.2.2 i

def productWordEquiv (t r : ℕ) : ProductVertex t r ≃ (ProductDirection t r → Bool) where
  toFun := productWord
  invFun w := (w ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr)
  left_inv _ := rfl
  right_inv w := by
    funext i
    rcases i with j | (j | j) <;> rfl

def productEncoding {t r d : ℕ} (coordinates : Fin d ≃ ProductDirection t r) :
    ProductVertex t r ≃ V600 d :=
  (productWordEquiv t r).trans (Equiv.arrowCongr coordinates.symm (Equiv.refl Bool))

theorem productEncoding_apply {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (w : ProductVertex t r) (i : Fin d) :
    productEncoding e w i = productWord w (e i) := rfl

theorem productWord_flip {t r : ℕ} (w : ProductVertex t r) (i : ProductDirection t r) :
    productWord (productFlip w i) = cubeFlip (productWord w) i := by
  funext j
  rcases i with a | (a | a) <;> rcases j with b | (b | b) <;>
    simp [productFlip, productWord, cubeFlip, Function.update]

theorem productEncoding_flip {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (w : ProductVertex t r) (i : Fin d) :
    productEncoding e (productFlip w (e i)) = cubeFlip (productEncoding e w) i := by
  funext j
  rw [productEncoding_apply, productWord_flip]
  by_cases equal : j = i
  · subst j
    simp [cubeFlip_at, productEncoding_apply]
  · rw [cubeFlip_away _ (fun h => equal (e.injective h)), cubeFlip_away _ equal]
    rfl

noncomputable def encodedPair {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (w : ProductVertex t r) (i : ProductDirection t r) : Finset (V600 d) := by
  classical exact {productEncoding e w, productEncoding e (productFlip w i)}

theorem encodedPair_reverse {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (w : ProductVertex t r) (i : ProductDirection t r) :
    encodedPair e (productFlip w i) i = encodedPair e w i := by
  classical simp [encodedPair, productFlip_twice, pair_comm]

noncomputable def encodedGraph {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (allow : ProductVertex t r → ProductDirection t r → Prop) : G600 d := by
  classical
  exact (univ.filter fun x : ProductVertex t r × ProductDirection t r => allow x.1 x.2).image
    (fun x => encodedPair e x.1 x.2)

theorem encodedGraph_host {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (allow : ProductVertex t r → ProductDirection t r → Prop) :
    encodedGraph e allow ⊆ cube600 d := by
  classical
  intro edge member
  obtain ⟨⟨w, j⟩, _, rfl⟩ := mem_image.mp member
  obtain ⟨i, rfl⟩ := e.surjective j
  unfold encodedPair
  exact (cube600_pair_iff_flip _ _).2 ⟨i, (productEncoding_flip e w i).symm⟩

theorem encodedGraph_insert {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (allow : ProductVertex t r → ProductDirection t r → Prop)
    {w : ProductVertex t r} {i : ProductDirection t r} (h : allow w i) :
    encodedPair e w i ∈ encodedGraph e allow := by
  classical
  exact mem_image.mpr ⟨(w, i), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem encodedGraph_membership {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (two : 2 ≤ t) (w : ProductVertex t r) (i : ProductDirection t r)
    (member : encodedPair e w i ∈ encodedGraph e (productEdge two)) :
    productEdge two w i := by
  classical
  obtain ⟨⟨v, j⟩, hv, pair⟩ := mem_image.mp member
  have vEdge : productEdge two v j := (mem_filter.mp hv).2
  obtain ⟨k, rfl⟩ := e.surjective i
  obtain ⟨l, rfl⟩ := e.surjective j
  have vHere : productEncoding e v ∈ encodedPair e w (e k) := by
    rw [← pair]
    simp [encodedPair]
  have vNext : productEncoding e (productFlip v (e l)) ∈ encodedPair e w (e k) := by
    rw [← pair]
    simp [encodedPair]
  rw [encodedPair, mem_insert, mem_singleton] at vHere vNext
  have vDiff : productEncoding e v ≠ productEncoding e (productFlip v (e l)) := by
    rw [productEncoding_flip]
    exact (cubeFlip_ne _ _).symm
  have directed {v : ProductVertex t r} : v = w → productFlip v (e l) = productFlip w (e k) → k = l := by
    intro h same
    subst v
    have sameWord := congrArg (productEncoding e) same
    rw [productEncoding_flip, productEncoding_flip] at sameWord
    exact (cubeFlip_injective_coord _ sameWord).symm
  rcases vHere with first | first <;> rcases vNext with second | second
  · exact (vDiff (first.trans second.symm)).elim
  · have same := directed ((productEncoding e).injective first)
      ((productEncoding e).injective second)
    subst l
    rwa [(productEncoding e).injective first] at vEdge
  · have reverse : productEdge two (productFlip v (e l)) (e l) := productEdge_reverse vEdge
    have start := (productEncoding e).injective second
    have finish := (productEncoding e).injective first
    have same := directed (v := productFlip v (e l)) start
      (by rw [productFlip_twice]; exact finish)
    subst l
    rwa [start] at reverse
  · exact (vDiff (first.trans second.symm)).elim

theorem encoded_product_avoids {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (two : 2 ≤ t) : ∀ c ∈ cycles600 d 4, ¬ c ⊆ encodedGraph e (productEdge two) := by
  classical
  intro c member sub
  obtain ⟨f, hf, rfl⟩ := mem_image.mp member
  obtain ⟨injective, host⟩ := (mem_filter.mp hf).2
  have edge {k : Fin 4} : ({f k, f (next600 k)} : Finset (V600 d)) ∈ circ600 f :=
    mem_image.mpr ⟨k, mem_univ _, rfl⟩
  obtain ⟨i, hi⟩ := (cube600_pair_iff_flip _ _).1 (host (edge (k := 0)))
  obtain ⟨j, hj⟩ := (cube600_pair_iff_flip _ _).1 (host (edge (k := 1)))
  obtain ⟨k, hk⟩ := (cube600_pair_iff_flip _ _).1 (host (edge (k := 2)))
  obtain ⟨l, hl⟩ := (cube600_pair_iff_flip _ _).1 (host (edge (k := 3)))
  have hi' : cubeFlip (f 0) i = f 1 := hi
  have hj' : cubeFlip (f 1) j = f 2 := hj
  have hk' : cubeFlip (f 2) k = f 3 := hk
  have hl' : cubeFlip (f 3) l = f 0 := hl
  obtain ⟨rfl, rfl, different⟩ := cube_square_opposite_directions
    (fun same => (by decide : (0 : Fin 4) ≠ 2) (injective _ _ same))
    (fun same => (by decide : (1 : Fin 4) ≠ 3) (injective _ _ same)) hi' hj' hk' hl'
  let inv := (productEncoding e).symm
  have flip {a b : V600 d} {m : Fin d} (h : cubeFlip a m = b) :
      productFlip (inv a) (e m) = inv b := by
    apply (productEncoding e).injective
    rw [productEncoding_flip]
    change cubeFlip ((productEncoding e) ((productEncoding e).symm a)) m =
      (productEncoding e) ((productEncoding e).symm b)
    simpa using h
  have graphEdge {a b : V600 d} {m : Fin d} (h : cubeFlip a m = b)
      (member : ({a, b} : Finset (V600 d)) ∈ encodedGraph e (productEdge two)) :
      productEdge two (inv a) (e m) := by
    apply encodedGraph_membership e
    rw [encodedPair, flip h]
    simpa [inv] using member
  exact product_no_square (fun h => different (e.injective h)) ⟨
    graphEdge hi' (sub (edge (k := 0))),
    by
      have rev : cubeFlip (f 0) j = f 3 := by rw [← hl', cubeFlip_twice]
      apply graphEdge rev
      rw [pair_comm]
      exact sub (edge (k := 3)),
    by rw [flip hi']; exact graphEdge hj' (sub (edge (k := 1))),
    by
      have rev : cubeFlip (f 0) j = f 3 := by rw [← hl', cubeFlip_twice]
      have last : cubeFlip (f 3) i = f 2 := by rw [← hk', cubeFlip_twice]
      rw [flip rev]
      apply graphEdge last
      rw [pair_comm]
      exact sub (edge (k := 2))⟩

theorem encoded_product_covered {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (two : 2 ≤ t) :
    ∀ ed ∈ cube600 d, ed ∉ encodedGraph e (productEdge two) →
      ed ∉ encodedGraph e (productReserved two) →
        ∃ c ∈ cycles600 d 4, c ⊆ insert ed (encodedGraph e (productEdge two)) := by
  classical
  intro ed inHost missing notReserved
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp inHost
  obtain ⟨b, _, rfl⟩ := mem_image.mp ha
  obtain ⟨i, hi⟩ := (cube600_pair_iff_flip a b).1 inHost
  subst b
  obtain ⟨w, rfl⟩ := (productEncoding e).surjective a
  rw [← productEncoding_flip] at missing notReserved ⊢
  change encodedPair e w (e i) ∉ _ at missing notReserved
  obtain ⟨j, diff, first, second, third⟩ := product_edge_covered
    (fun h => missing (encodedGraph_insert e _ h))
    (fun h => notReserved (encodedGraph_insert e _ h))
  obtain ⟨k, rfl⟩ := e.surjective j
  obtain ⟨c, hc, edges⟩ := cube_rectangle_mem_cycles600 (productEncoding e w)
    (fun same : i = k => diff (congrArg e same.symm))
  refine ⟨c, hc, ?_⟩
  intro ed member
  rcases edges ed member with h | h | h | h
  · rw [h, ← productEncoding_flip]
    exact mem_insert_self _ _
  · rw [h, ← productEncoding_flip]
    exact mem_insert_of_mem (encodedGraph_insert e _ first)
  · rw [h, ← productEncoding_flip, ← productEncoding_flip]
    exact mem_insert_of_mem (encodedGraph_insert e _ second)
  · rw [h, ← productEncoding_flip, ← productEncoding_flip, ← productEncoding_flip,
      productFlip_comm w (e i) (e k)]
    exact mem_insert_of_mem (encodedGraph_insert e _ third)

theorem extend_encoded_product {t r d : ℕ} (e : Fin d ≃ ProductDirection t r)
    (two : 2 ≤ t) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧
      F.card ≤ (encodedGraph e (productEdge two)).card +
        (encodedGraph e (productReserved two)).card := by
  obtain ⟨F, sat, _, bound⟩ := complete_saturation_within_reserved_edges
    (cube600 d) (encodedGraph e (productEdge two)) (encodedGraph e (productReserved two))
    (cycles600 d 4) (encodedGraph_host _ _) (encodedGraph_host _ _)
    (encoded_product_avoids e two) (encoded_product_covered e two)
  exact ⟨F, sat, bound⟩
