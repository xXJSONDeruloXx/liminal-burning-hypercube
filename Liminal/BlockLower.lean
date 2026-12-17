import Liminal.Blocks

/-! A purely scalar certificate for a lower bound in every finite dimension. -/
noncomputable section
open Real Finset
namespace Liminal.Game

theorem block_lower {n k L N : ℕ} {u : Block} {h q t r δ ε : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hN : 0 < N) (hu : u.feasible h)
    (hp : ∃ m : ℕ, m ≤ n ∧ (m:ℝ) = n*u.p)
    (hq : 0 ≤ q) (hq' : q < 1) (ht : 0 ≤ t) (ht' : t ≤ 1/4) (hr : 0 ≤ r)
    (small : 2*((N:ℝ)+L+2) < exp (t*r - 8*n*t^2))
    (cap : ((N*k:ℕ):ℝ) * exp (-log ((1-q)/2)*r - n*log 2*(1-q^2*(1-h))) ≤ 1/2)
    (room : r < n*δ) (margin : δ ≤ (1-q^2)/2)
    (time : (L:ℝ)/n + δ ≤ u.tau q) (he : 0 ≤ ε) (slack : u.tau q ≤ (L:ℝ)/n + ε)
    (deadline : (N:ℝ) + r ≤ n*(u.deadline q - ε)) :
    ¬ finishes n k N := by
  obtain ⟨m,hm,hp⟩ := hp
  obtain ⟨P,_,hP⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset (Fin n)).card by simpa using hm)
  have ph : (P.card:ℝ) = n*u.p := hP.symm ▸ hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl' : (0:ℝ) < L := by exact_mod_cast hL
  have hq1 : q ∈ Set.Icc (0:ℝ) 1 := ⟨hq,hq'.le⟩
  let s := fun j : ℕ => (j:ℝ)/L
  have hs (j : ℕ) (hj : j < L) : s j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold s; positivity, (div_le_one hl').mpr (by exact_mod_cast hj.le)⟩
  have scale (j : ℕ) : (n:ℝ) * (s j * (L/n)) = j := by
    unfold s; field_simp
  have hlen : (0:ℝ) ≤ (L:ℝ)/n := by positivity
  have ha : 0 < -log ((1-q)/2) := neg_pos.mpr (log_neg (by linarith) (by linarith))
  apply profile_lower (u := fun j => profile P u q (s j)) (z := pair P (-1) 0)
    (L := L) hN _ _ ht ht' ha small
  · intro j hj i
    exact slope_bound (profile_bound hu (hs j hj) hq P i) hq'
  · intro j hj
    have hl : 0 < log 2 := log_pos (by norm_num)
    rw [entropy_pair ph]
    apply le_trans _ cap
    gcongr
    exact Block.budget_bound hu hq1 (hs j hj)
  · intro j hj i hi
    have h := Block.separation_bound hu (hs i (hi.trans hj)) (hs j hj) le_rfl hlen time margin
    have hh := mul_le_mul_of_nonneg_left h hn'.le
    have eg : gap (profile P u q (s j)) (profile P u q (s i)) =
        n * u.separation q (s i) (s j) := by
      rw [gap_symm]
      exact gap_pair ph _ _ _ _
    rw [eg]
    linarith [scale i,scale j]
  · intro i hi
    have h := Block.target_bound hu hq1 (hs i hi) le_rfl hlen he slack
    have hh := mul_le_mul_of_nonneg_left h hn'.le
    have eg : gap (pair P (-1) 0) (profile P u q (s i)) = n * u.target q (s i) := by
      unfold profile Block.target
      rw [gap_pair ph]
      ring
    rw [eg]
    linarith [scale i]
  · intro x
    have h := Block.late_bound u (le_refl ((L:ℝ)/n)) slack (le_refl ((1-u.p)/2))
    have hh := mul_le_mul_of_nonneg_left h hn'.le
    rw [mul_add,mul_div_cancel₀ _ hn'.ne'] at hh
    linarith [late_pair ph x]
  · intro i
    unfold pair
    split <;> norm_num
  · intro j hj i
    exact (profile_bound hu (hs j hj) hq P i).trans_lt hq'

end Liminal.Game
