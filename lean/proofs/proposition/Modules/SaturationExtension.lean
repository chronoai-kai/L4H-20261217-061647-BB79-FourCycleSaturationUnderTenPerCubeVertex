import Target
import Mathlib

open Finset

theorem complete_saturation_within_reserved_edges {α : Type} [DecidableEq α]
    (E start reserved : Finset α) (forbidden : Finset (Finset α))
    (startInHost : start ⊆ E) (reservedInHost : reserved ⊆ E)
    (avoids : ∀ c ∈ forbidden, ¬ c ⊆ start)
    (covers : ∀ e ∈ E, e ∉ start → e ∉ reserved →
      ∃ c ∈ forbidden, c ⊆ insert e start) :
    ∃ F, sat600 E forbidden F ∧ start ⊆ F ∧ F.card ≤ start.card + reserved.card := by
  classical
  let candidates := (start ∪ reserved).powerset.filter
    (fun F => start ⊆ F ∧ ∀ c ∈ forbidden, ¬ c ⊆ F)
  have initial : start ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr subset_union_left, Subset.rfl, avoids⟩
  obtain ⟨F, member, largest⟩ := exists_max_image candidates card ⟨start, initial⟩
  obtain ⟨inUnion, containsStart, avoidsF⟩ := mem_filter.mp member
  have cardBound := (Finset.card_le_card (mem_powerset.mp inUnion)).trans
    (Finset.card_union_le start reserved)
  refine ⟨F, ⟨(mem_powerset.mp inUnion).trans (union_subset startInHost reservedInHost),
    avoidsF, ?_⟩, containsStart, cardBound⟩
  intro e inHost missing
  by_cases isReserved : e ∈ reserved
  · by_contra! remainsFree
    have extended : insert e F ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨mem_union_right _ isReserved,
        mem_powerset.mp inUnion⟩), containsStart.trans (subset_insert _ _), remainsFree⟩
    exact (not_le_of_gt (card_lt_card (ssubset_insert missing))) (largest _ extended)
  · obtain ⟨c, hc, witness⟩ := covers e inHost (fun h => missing (containsStart h)) isReserved
    exact ⟨c, hc, witness.trans (insert_subset_insert _ containsStart)⟩
