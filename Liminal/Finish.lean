import Liminal.Game

/-! Implementing a list of planned ignitions. If an entry has already burned,
fire from an earlier source dominates it by the triangle inequality. -/
namespace Liminal.Game
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (d : V → V → ℕ)

/-- A purely metric certificate, fixed once the opening is known.
Before release time r all entries come from the opening. At time r
the preceding balls leave fewer than k vertices uncovered. -/
structure Plan (k N : ℕ) (O : Finset V) where
  r : ℕ
  a : ℕ → V
  early : ∀ i < r, a i ∈ O
  release : ∀ U : Finset V, k ≤ U.card → ∃ x ∈ U, ∃ i < r, i + d (a i) x ≤ r
  finalCover : ∀ x, ∃ i < N, i + d (a i) x < N

variable {d} {k N : ℕ} {O : Finset V}

private theorem planned_available (P : Plan d k N O) {t : ℕ} {S : History V}
    {R M : Finset V} (hm : legal d k S R t M) (ho : O ⊆ R ∪ M)
    (past : ∀ i < t, reached d S i (P.a i))
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (hx : ¬ reached d S t (P.a t)) : P.a t ∈ R ∪ M := by
  by_cases h : t < P.r
  · exact ho (P.early _ h)
  have short : (fresh d S R t).card < k := by
    by_contra! hn
    obtain ⟨x,hf,i,hi,hd⟩ := P.release _ hn
    obtain ⟨p,hp,hpi⟩ := past i (by omega)
    have he := tri p.2 (P.a i) x
    exact (mem_filter.mp hf).2.2 ⟨p,hp,by omega⟩
  by_cases hr : P.a t ∈ R
  · exact mem_union_left _ hr
  have eq := eq_of_subset_of_card_le hm.1 (by rw [hm.2,min_eq_right short.le])
  rw [eq]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hr,hx⟩)

private theorem implement (P : Plan d k N O) (hk : 0 < k)
    (self : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    {S : History V} {R M : Finset V} {t fuel : ℕ}
    (ht : t + (fuel+1) = N) (hm : legal d k S R t M) (ho : O ⊆ R ∪ M)
    (past : ∀ i < t, reached d S i (P.a i)) (hl : ¬ ∀ x, reached d S t x) :
    ∃ x ∈ R ∪ M, ¬ reached d S t x ∧
      win d k fuel (t+1) (insert (t,x) S) (R ∪ M) := by
  induction fuel generalizing t S R M <;> (
    have choice : ∃ x ∈ R ∪ M, ¬ reached d S t x ∧
        reached d (insert (t,x) S) t (P.a t) := by
      by_cases h : reached d S t (P.a t)
      · obtain ⟨x,hx,hu⟩ := available d hk hm hl
        exact ⟨x,hx,hu,reached_mono d (subset_insert _ _) le_rfl h⟩
      · exact ⟨P.a t,planned_available P hm ho past tri h,h,
          (t,P.a t),mem_insert_self _ _,by simp [self]⟩
    obtain ⟨x,hx,hu,hp⟩ := choice
    refine ⟨x,hx,hu,?_⟩
    have next : ∀ i < t+1, reached d (insert (t,x) S) i (P.a i) := by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact reached_mono d (subset_insert _ _) le_rfl (past i h)
      · exact hp
    rw [win]
    first
    | intro y
      obtain ⟨i,hi,hy⟩ := P.finalCover y
      obtain ⟨p,hh,hd⟩ := next i (by omega)
      have he := tri p.2 (P.a i) y
      exact ⟨p,hh,by omega⟩
    | by_cases done : ∀ y, reached d (insert (t,x) S) (t+1) y
      · exact Or.inl done
      right
      intro M' hm'
      rename_i fuel ih
      exact ih (by omega) hm' (ho.trans (subset_union_left)) next done)

theorem finish (hk : 0 < k) (hN : 0 < N)
    (self : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (hplan : ∀ O, legal d k ∅ ∅ 0 O → Nonempty (Plan d k N O)) :
    win d k N 0 ∅ ∅ := by
  cases N with
  | zero => omega
  | succ fuel =>
    rw [win]
    by_cases done : ∀ y, reached d ∅ 0 y
    · exact Or.inl done
    right
    intro M hm
    obtain ⟨P⟩ := hplan M hm
    exact implement P hk self tri (by omega) hm subset_union_right (by simp) done

theorem cube_finish {n : ℕ} (hk : 0 < k) (hN : 0 < N)
    (hplan : ∀ O : Finset (Cube n), legal hamming k ∅ ∅ 0 O →
      Nonempty (Plan hamming k N O)) : finishes n k N :=
  finish hk hN (by intro x; simp [hamming]) triangle hplan

end Liminal.Game
