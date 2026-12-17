import Liminal.Game
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Finite combinatorial argument in Section 5. -/
namespace Liminal.Game
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (d : V → V → ℕ)

/-- Any vertex from a former menu may be selected now. -/
def allowed (C : ℕ → Finset V) (t : ℕ) (x : V) : Prop := ∃ j ≤ t, x ∈ C j

def hit (U : Finset V) (t : ℕ) (p : ℕ × V) :=
  U.filter fun x => p.1 + d p.2 x ≤ t

/-- Pure counting conditions, with no quantifiers over plays or strategies. -/
structure Supply (k N : ℕ) (C : ℕ → Finset V) (T : Finset V) : Prop where
  menus : ∀ t < N, C t = univ ∨
    ∃ b : ℕ, t*b + (t+1)*k ≤ (C t).card ∧
      ∀ i < t, ∀ x, allowed C i x → (hit d (C t) t (i,x)).card ≤ b
  terminal : ∃ b : ℕ, N*b < T.card ∧
    ∀ i < N, ∀ x, allowed C i x → (hit d T (N-1) (i,x)).card ≤ b

variable {d} {k N t : ℕ} {C : ℕ → Finset V} {T R : Finset V} {S : History V}

private theorem choose_menu (cert : Supply d k N C T)
    (ht : t < N) (hs : S.card ≤ t) (hr : R.card ≤ t*k)
    (hist : ∀ p ∈ S, p.1 < t ∧ allowed C p.1 p.2) :
    ∃ M, legal d k S R t M ∧ M ⊆ C t := by
  rcases cert.menus t ht with h|⟨b,hb,hc⟩
  · obtain ⟨M,hm⟩ := menu_exists d k S R t
    exact ⟨M,hm,h.symm ▸ subset_univ M⟩
  let B := S.biUnion (hit d (C t) t)
  have hB : B.card ≤ t*b := by
    apply le_trans (card_biUnion_le_card_mul S _ b ?_) (Nat.mul_le_mul_right b hs)
    exact fun p hp => hc p.1 (hist p hp).1 p.2 (hist p hp).2
  let U := C t \ (B ∪ R)
  have hU : k ≤ U.card := by
    have h₁ := card_union_le B R
    have h₂ : (C t).card ≤ U.card + (B ∪ R).card := card_le_card_sdiff_add_card
    rw [Nat.add_mul, one_mul] at hb
    omega
  obtain ⟨M,hM,hk⟩ := exists_subset_card_eq hU
  have hsub : M ⊆ fresh d S R t := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (hM hx)
    refine mem_filter.mpr ⟨mem_univ _, fun h => h₂ (mem_union_right _ h), ?_⟩
    rintro ⟨p,hp,hpx⟩
    exact h₂ (mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨h₁,hpx⟩⟩))
  have hle := card_le_card hsub
  rw [hk] at hle
  exact ⟨M,⟨hsub,hk.trans (min_eq_left hle).symm⟩,fun _ hx => (mem_sdiff.mp (hM hx)).1⟩

private theorem survives (cert : Supply d k N C T) (ht : t ≤ N)
    (hs : S.card ≤ t) (hist : ∀ p ∈ S, p.1 < t ∧ allowed C p.1 p.2) :
    ¬ ∀ x, reached d S (N-1) x := by
  obtain ⟨b,hb,hc⟩ := cert.terminal
  intro all
  have hsub : T ⊆ S.biUnion (hit d T (N-1)) := by
    intro x hx
    obtain ⟨p,hp,h⟩ := all x
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx,h⟩⟩
  have he := card_biUnion_le_card_mul S (hit d T (N-1)) b
    (fun p hp => hc p.1 (lt_of_lt_of_le (hist p hp).1 ht) p.2 (hist p hp).2)
  exact (not_le.mpr hb) ((card_le_card hsub).trans (he.trans (Nat.mul_le_mul_right b (hs.trans ht))))

theorem delay_aux (C : ℕ → Finset V)
    (menus : ∀ {t : ℕ} {S : History V} {R : Finset V}, t < N → S.card ≤ t →
      R.card ≤ t*k → (∀ p ∈ S, p.1 < t ∧ allowed C p.1 p.2) →
      ∃ M, legal d k S R t M ∧ M ⊆ C t)
    (terminal : ∀ {t : ℕ} {S : History V}, t ≤ N → S.card ≤ t →
      (∀ p ∈ S, p.1 < t ∧ allowed C p.1 p.2) → ¬ ∀ x, reached d S (N-1) x)
    (fuel : ℕ) (ht : t + fuel = N)
    (hs : S.card ≤ t) (hr : R.card ≤ t*k)
    (hist : ∀ p ∈ S, p.1 < t ∧ allowed C p.1 p.2)
    (old : ∀ x ∈ R, allowed C t x) : ¬ win d k fuel t S R := by
  induction fuel generalizing t S R with
  | zero =>
    simp only [Nat.add_zero] at ht
    rw [win,ht]
    exact terminal (by omega) hs hist
  | succ fuel ih =>
    rw [win]
    rintro (done|go)
    · exact terminal (by omega) hs hist
        (fun x => reached_mono d (Finset.Subset.refl _) (by omega) (done x))
    obtain ⟨M,hm,hc⟩ := menus (by omega) hs hr hist
    obtain ⟨x,hx,_,hw⟩ := go M hm
    have hAll : ∀ y ∈ R ∪ M, allowed C t y := by
      intro y hy
      exact (mem_union.mp hy).elim (old y) (fun h => ⟨t,le_rfl,hc h⟩)
    apply ih (t := t+1) (S := insert (t,x) S) (R := R ∪ M) (by omega) _ _ _ _ hw
    · exact (card_insert_le _ _).trans (by omega)
    · rw [Nat.add_mul,one_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hr (hm.2.le.trans (min_le_left _ _)))
    · intro p hp
      rcases mem_insert.mp hp with rfl|hh
      · exact ⟨Nat.lt_succ_self _,hAll x hx⟩
      · exact ⟨Nat.lt_succ_of_lt (hist p hh).1,(hist p hh).2⟩
    · intro y hy
      obtain ⟨j,hj,h⟩ := hAll y hy
      exact ⟨j,by omega,h⟩

theorem delay (cert : Supply d k N C T) : ¬ win d k N 0 ∅ ∅ := by
  apply delay_aux (N := N) (d := d) (k := k) C (fun ht hs hr hi => choose_menu cert ht hs hr hi)
    (fun ht hs hi => survives cert ht hs hi) N (by omega) <;> simp

theorem cube_delay {n : ℕ} {U : ℕ → Finset (Cube n)} {A : Finset (Cube n)}
    (cert : Supply hamming k N U A) : ¬ finishes n k N := delay cert

end Liminal.Game
