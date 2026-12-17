import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

abbrev V600 (d : ℕ) := Fin d → Bool
abbrev G600 (d : ℕ) := Finset (Finset (V600 d))

def cube600 (d : ℕ) : G600 d :=
  Finset.univ.biUnion fun u : V600 d =>
    (Finset.univ.filter fun v : V600 d =>
      (Finset.univ.filter fun i => u i ≠ v i).card = 1).image fun v => {u,v}

def sat600 {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (F : Finset α) : Prop :=
  F ⊆ E ∧ (∀ c ∈ C, ¬ c ⊆ F) ∧
    ∀ e ∈ E, e ∉ F → ∃ c ∈ C, c ⊆ insert e F

def exact600 {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (r : ℕ) : Prop :=
  (∃ F, sat600 E C F ∧ F.card = r) ∧ ∀ F, sat600 E C F → r ≤ F.card

def next600 {l : ℕ} (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def circ600 {d l : ℕ} (f : Fin l → V600 d) : G600 d :=
  Finset.univ.image fun i => {f i, f (next600 i)}

def cycles600 (d l : ℕ) : Finset (G600 d) :=
  (Finset.univ.filter fun f : Fin l → V600 d =>
    (∀ i j, f i = f j → i = j) ∧ circ600 f ⊆ cube600 d).image circ600

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2^d