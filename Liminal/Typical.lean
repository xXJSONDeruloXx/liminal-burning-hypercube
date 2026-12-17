import Liminal.Tail

/-! Count vertices passing finitely many tests by controlling their atom size. -/
noncomputable section
open Real Finset
namespace Liminal.Game
variable {n : ℕ} {u : Fin n → ℝ} {t r : ℝ} {J : Finset (Fin n → ℝ)}

open Classical in
def good (u : Fin n → ℝ) (J : Finset (Fin n → ℝ)) (r : ℝ) :=
  univ.filter (fun x => ∀ f ∈ J, gain u f x ≤ r)

@[simp] lemma mem_good {x : Cube n} : x ∈ good u J r ↔ ∀ f ∈ J, gain u f x ≤ r := by
  simp [good]

lemma majority (hu : ∀ i, |u i| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (hj : ∀ f ∈ J, ∀ i, |f i| ≤ 1)
    (small : 2*(J.card:ℝ) < exp (t*r - 8*n*t^2)) :
    1/2 < ∑ x ∈ good u J r, law u x := by
  have hh := bad_weight hu ht ht' J hj (univ \ good u J r) (by
    intro x hx
    have h := (mem_sdiff.mp hx).2
    rw [mem_good] at h
    push_neg at h
    obtain ⟨f,hf,h⟩ := h
    exact ⟨f,hf,h.le⟩)
  have hs := sum_sdiff (f := law u) (subset_univ (good u J r))
  rw [total_law] at hs
  by_contra! hn
  have hl : 1/2 ≤ ∑ x ∈ univ \ good u J r, law u x := by linarith
  linarith [mul_le_mul_of_nonneg_right hl (exp_pos (t*r-8*n*t^2)).le]

def slope (s : ℝ) := (log (coin s true) - log (coin s false))/2
def entropy (u : Fin n → ℝ) := ∑ i, binEntropy ((1+u i)/2)

lemma log_law (hu : ∀ i, |u i| < 1) (x : Cube n) :
    log (law u x) = gain u (fun i => slope (u i)) x - entropy u := by
  have hp (i : Fin n) : coin (u i) (x i) ≠ 0 := by
    have h := abs_lt.mp (hu i)
    cases x i <;> simp [coin,sgn] <;> linarith [h.1,h.2]
  rw [law,log_prod _ _ (fun i _ => hp i),gain,entropy,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold slope coin binEntropy bit sgn
  cases x i <;> simp only [if_true, Bool.false_eq_true,if_false,mul_one,mul_neg_one,log_inv,
    show 1-(1+u i)/2 = (1+ -u i)/2 by ring] <;> ring

/-- One additional test controls the logarithm of the point mass. -/
theorem many_good {K : ℕ} {L : ℝ} (hu : ∀ i, |u i| < 1) (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    (hj : ∀ f ∈ J, ∀ i, |f i| ≤ 1) (hl : 0 < L) (hs : ∀ i, |slope (u i)| ≤ L)
    (small : 2*((J.card:ℝ)+1) < exp (t*r - 8*n*t^2))
    (cap : (K:ℝ) * exp (L*r - entropy u) ≤ 1/2) :
    K ≤ (good u J r).card := by
  classical
  let f := fun i => slope (u i) / L
  let I := insert f J
  have hi : ∀ g ∈ I, ∀ i, |g i| ≤ 1 := by
    intro g hg i
    rcases mem_insert.mp hg with rfl|h
    · dsimp [f]
      rw [abs_div,abs_of_pos hl]
      exact (div_le_one hl).mpr (hs i)
    · exact hj _ h i
  have hc : (I.card:ℝ) ≤ (J.card:ℝ)+1 := by exact_mod_cast card_insert_le f J
  have hm := majority (fun i => (hu i).le) ht ht' hi
    (show 2*(I.card:ℝ) < exp (t*r-8*n*t^2) by linarith)
  have point (x : Cube n) (hx : x ∈ good u I r) : law u x ≤ exp (L*r - entropy u) := by
    have hg := mem_good.mp hx f (mem_insert_self _ _)
    have he : L*gain u f x = gain u (fun i => slope (u i)) x := by
      unfold gain f
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_assoc,mul_div_cancel₀ _ hl.ne']
    by_cases h0 : law u x = 0
    · rw [h0]; exact (exp_pos _).le
    have hp := (law_nn (fun i => (hu i).le) x).lt_of_ne (Ne.symm h0)
    rw [← log_le_iff_le_exp hp, log_law hu, ← he]
    gcongr
  have hsub : good u I r ⊆ good u J r := by
    intro x hx
    exact mem_good.mpr fun g hg => mem_good.mp hx g (mem_insert_of_mem hg)
  apply le_trans _ (card_le_card hsub)
  have hh := sum_le_card_nsmul _ _ _ point
  rw [nsmul_eq_mul] at hh
  by_contra! h
  have hj' : ((good u I r).card:ℝ) < K := by exact_mod_cast h
  linarith [mul_lt_mul_of_pos_right hj' (exp_pos (L*r-entropy u))]

end Liminal.Game
