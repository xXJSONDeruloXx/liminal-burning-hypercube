import Liminal.Typical
import Liminal.Delay

/-! A lower bound for the actual persistent game from real-valued profiles.
The hypotheses only involve real inequalities and the chosen schedule. -/
noncomputable section
open Real Finset
namespace Liminal.Game
variable {n k N L : ℕ}

def gap (u v : Fin n → ℝ) : ℝ := (n - ∑ i, u i * v i)/2

lemma gap_symm (u v : Fin n → ℝ) : gap u v = gap v u := by
  unfold gap
  simp only [mul_comm]

lemma gap_bit (x y : Cube n) : gap (bit x) (bit y) = hamming x y := by
  unfold gap
  linarith [bit_hamming x y]

lemma good_gap {u f : Fin n → ℝ} {J : Finset (Fin n → ℝ)} {x : Cube n} {r : ℝ}
    (hx : x ∈ good u J r) (hf : f ∈ J) : gap f u ≤ gap f (bit x) + r/2 := by
  have hg := mem_good.mp hx f hf
  simp only [gain,mul_sub,sum_sub_distrib] at hg
  unfold gap
  linarith

open Classical in
def tests (S : History (Cube n)) := S.image (fun p => bit p.2)

lemma tests_box (S : History (Cube n)) : ∀ f ∈ tests S, ∀ i, |f i| ≤ 1 := by
  intro f hf i
  obtain ⟨p,_,rfl⟩ := mem_image.mp hf
  exact (bit_abs _ _).le

lemma survivor {z : Fin n → ℝ} {t r : ℝ} (hz : ∀ i, |z i| ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (small : 2*(N:ℝ) < exp (t*r - 8*n*t^2))
    {S : History (Cube n)} (hs : S.card ≤ N)
    (far : ∀ p ∈ S, N + r/2 ≤ p.1 + gap z (bit p.2)) (hN : 0 < N) :
    ¬ ∀ x, reached hamming S (N-1) x := by
  have hc : ((tests S).card:ℝ) ≤ N := by exact_mod_cast (card_image_le.trans hs : (tests S).card ≤ N)
  have hm := majority hz ht ht' (tests_box S)
    (show 2*((tests S).card:ℝ) < exp (t*r - 8*n*t^2) by linarith)
  have he : (good z (tests S) r).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at hm
    norm_num at hm
  obtain ⟨x,hx⟩ := he
  intro all
  obtain ⟨p,hp,hd⟩ := all x
  have hh := good_gap (f := bit p.2) hx (mem_image_of_mem _ hp)
  rw [gap_symm,gap_bit] at hh
  have hh' : (p.1:ℝ) + hamming p.2 x < N := by exact_mod_cast (show p.1 + hamming p.2 x < N by omega)
  linarith [far p hp]

/-- At all capacities, even if arbitrary cube vertices could be ignited. -/
theorem volume_lower {t r : ℝ} (hN : 0 < N)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (small : 2*(N:ℝ) < exp (t*r - 8*n*t^2))
    (deadline : 2*(N:ℝ) + r ≤ n) : ¬ finishes n k N := by
  apply delay_aux (N := N) (k := k) (d := hamming) (fun _ => univ) _ _ N (by omega) (by simp) (by simp) (by simp) (by simp)
  · intro t S R _ _ _ _
    obtain ⟨M,hM⟩ := menu_exists hamming k S R t
    exact ⟨M,hM,subset_univ _⟩
  · intro j S hj hs _
    apply survivor (z := fun _ => 0) (by simp) ht ht' small (hs.trans hj) _ hN
    intro p _
    simp only [gap,zero_mul,sum_const_zero,sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) p.1]

theorem profile_lower {u : ℕ → Fin n → ℝ} {z : Fin n → ℝ} {t r A : ℝ}
    (hN : 0 < N) (hz : ∀ i, |z i| ≤ 1) (hu : ∀ j < L, ∀ i, |u j i| < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hA : 0 < A)
    (small : 2*((N:ℝ)+L+2) < exp (t*r - 8*n*t^2))
    (slopeMax : ∀ j < L, ∀ i, |slope (u j i)| ≤ A)
    (cap : ∀ j < L, ((N*k:ℕ):ℝ) * exp (A*r - entropy (u j)) ≤ 1/2)
    (sep : ∀ j < L, ∀ s < j, (j:ℝ) + r < s + gap (u j) (u s))
    (target : ∀ s < L, (N:ℝ) + r ≤ s + gap z (u s))
    (late : ∀ x : Cube n, (N:ℝ) + r/2 ≤ L + gap z (bit x)) :
    ¬ finishes n k N := by
  classical
  let J := insert z ((range L).image u)
  let C := fun j => if j < L then good (u j) J r else univ
  have hc : J.card ≤ L+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (card_range L).le) _)
  have hJ : ∀ f ∈ J, ∀ i, |f i| ≤ 1 := by
    intro f hf i
    rcases mem_insert.mp hf with rfl|hf
    · exact hz i
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact (hu _ (mem_range.mp hj) i).le
  have old {i : ℕ} {x : Cube n} (hi : i < L) (hx : allowed C i x) :
      ∃ s ≤ i, x ∈ good (u s) J r := by
    obtain ⟨s,hs,h⟩ := hx
    exact ⟨s,hs,by simpa [C,hs.trans_lt hi] using h⟩
  apply delay_aux (N := N) (k := k) (d := hamming) C _ _ N (by omega) (by simp) (by simp) (by simp) (by simp)
  · intro j S R hj hs hr hist
    by_cases hjL : j < L
    case neg =>
      obtain ⟨M,hM⟩ := menu_exists hamming k S R j
      exact ⟨M,hM,by simp [C,hjL]⟩
    let I := J ∪ tests S
    let G := good (u j) I r
    have hi : ∀ f ∈ I, ∀ i, |f i| ≤ 1 :=
      fun f hf => (mem_union.mp hf).elim (hJ f) (tests_box S f)
    have hcard : I.card ≤ L + 1 + N := (card_union_le _ _).trans
      (Nat.add_le_add hc (card_image_le.trans (hs.trans hj.le)))
    have hcard' : (I.card:ℝ) ≤ (L:ℝ)+1+N := by exact_mod_cast hcard
    have hg : N*k ≤ G.card :=
      many_good (hu j hjL) ht ht' hi hA (slopeMax j hjL) (by linarith) (cap j hjL)
    have enough : k ≤ (G \ R).card := by
      have h : G.card ≤ (G \ R).card + R.card := card_le_card_sdiff_add_card
      have hm := Nat.mul_le_mul_right k (show j+1 ≤ N by omega)
      rw [Nat.add_mul,one_mul] at hm
      omega
    obtain ⟨M,hm,hk⟩ := exists_subset_card_eq enough
    have freshM : M ⊆ fresh hamming S R j := by
      intro x hx
      obtain ⟨hxg,hxr⟩ := mem_sdiff.mp (hm hx)
      refine mem_filter.mpr ⟨mem_univ _,hxr,?_⟩
      rintro ⟨p,hp,hd⟩
      obtain ⟨hij,hx'⟩ := hist p hp
      obtain ⟨s,hsi,hsg⟩ := old (hij.trans hjL) hx'
      have h1 := good_gap (f := u j) hsg
        (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hjL)))
      have h2 := good_gap (f := bit p.2) hxg
        (mem_union_right _ (show bit p.2 ∈ tests S from mem_image_of_mem _ hp))
      rw [gap_symm,gap_bit] at h2
      have hd' : (p.1:ℝ) + hamming p.2 x ≤ j := by exact_mod_cast hd
      have hsi' : (s:ℝ) ≤ p.1 := by exact_mod_cast hsi
      have hsep := sep j hjL s (hsi.trans_lt hij)
      linarith
    have hl := card_le_card freshM
    rw [hk] at hl
    refine ⟨M,⟨freshM,hk.trans (min_eq_left hl).symm⟩,?_⟩
    intro x hx
    simp only [C,if_pos hjL,mem_good]
    exact fun f hf => mem_good.mp (mem_sdiff.mp (hm hx)).1 f (mem_union_left _ hf)
  · intro j S hj hs hist
    apply survivor hz ht ht' (r := r) (by linarith [Nat.cast_nonneg (α := ℝ) L]) (hs.trans hj) _ hN
    intro p hp
    by_cases h : p.1 < L
    · obtain ⟨s,hsi,hsg⟩ := old h (hist p hp).2
      have hh := good_gap (f := z) hsg (mem_insert_self _ _)
      have hs' : (s:ℝ) ≤ p.1 := by exact_mod_cast hsi
      linarith [target s (hsi.trans_lt h)]
    · have hj' : (L:ℝ) ≤ p.1 := by exact_mod_cast le_of_not_gt h
      linarith [late p.2]

end Liminal.Game
