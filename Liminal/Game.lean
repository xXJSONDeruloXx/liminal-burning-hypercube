import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! A perfect-information finite-horizon game. Round indices start at zero.
A source is recorded by its ignition index and vertex. Reusing a previously
revealed unburned vertex is legal. The final test allows no extra spread. -/
namespace Liminal.Game
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Cube (n : ℕ) := Fin n → Bool

def hamming {n : ℕ} (x y : Cube n) : ℕ := (univ.filter (fun i => x i ≠ y i)).card

theorem triangle {n : ℕ} (x y z : Cube n) :
    hamming x z ≤ hamming x y + hamming y z := by
  unfold hamming
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  by_cases h : x i = y i
  · exact Or.inr (h ▸ hi)
  · exact Or.inl h

variable (d : V → V → ℕ)
abbrev History (V : Type*) := Finset (ℕ × V)

def reached (S : History V) (t : ℕ) (x : V) : Prop :=
  ∃ p ∈ S, p.1 + d p.2 x ≤ t

instance (S : History V) (t : ℕ) (x : V) : Decidable (reached d S t x) := by
  unfold reached
  infer_instance

def fresh (S : History V) (R : Finset V) (t : ℕ) :=
  univ.filter (fun x => x ∉ R ∧ ¬ reached d S t x)

def legal (k : ℕ) (S : History V) (R : Finset V) (t : ℕ) (M : Finset V) : Prop :=
  M ⊆ fresh d S R t ∧ M.card = min k (fresh d S R t).card

theorem menu_exists (k : ℕ) (S : History V) (R : Finset V) (t : ℕ) :
    ∃ M, legal d k S R t M := by
  exact Finset.exists_subset_card_eq (min_le_right k (fresh d S R t).card)

/-- At most 'fuel' further ignitions. When fuel is zero, the last ignition
has happened at index t-1. Otherwise the next spread is at index t. -/
def win (k : ℕ) : ℕ → ℕ → History V → Finset V → Prop
  | 0, t, S, _ => ∀ x, reached d S (t-1) x
  | fuel+1, t, S, R => (∀ x, reached d S t x) ∨
    ∀ M, legal d k S R t M → ∃ x ∈ R ∪ M, ¬ reached d S t x ∧
      win k fuel (t+1) (insert (t,x) S) (R ∪ M)

def finishes (n k N : ℕ) : Prop :=
  win (V := Cube n) hamming k N 0 ∅ ∅

theorem available {k t : ℕ} {S : History V} {R M : Finset V}
    (hk : 0 < k) (hm : legal d k S R t M) (hl : ¬ ∀ x, reached d S t x) :
    ∃ x ∈ R ∪ M, ¬ reached d S t x := by
  obtain ⟨x,hx⟩ := not_forall.mp hl
  by_cases hr : x ∈ R
  · exact ⟨x,mem_union_left _ hr,hx⟩
  have hf : x ∈ fresh d S R t := mem_filter.mpr ⟨mem_univ _, hr, hx⟩
  have hp := card_pos.mpr (show (fresh d S R t).Nonempty from ⟨x,hf⟩)
  have hpos : 0 < M.card := hm.2.symm ▸ lt_min hk hp
  obtain ⟨y,hy⟩ := card_pos.mp hpos
  exact ⟨y,mem_union_right _ hy,(mem_filter.mp (hm.1 hy)).2.2⟩

omit [Fintype V] [DecidableEq V] in
theorem reached_mono {t u : ℕ} {S S' : History V} {x : V}
    (hs : S ⊆ S') (ht : t ≤ u) (hx : reached d S t x) : reached d S' u x := by
  obtain ⟨p,hp,h⟩ := hx
  exact ⟨p,hs hp,h.trans ht⟩

end Liminal.Game
