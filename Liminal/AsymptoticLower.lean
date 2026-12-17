import Liminal.Robust
import Liminal.Scalars

/-! Uniform lower estimate. The threshold depends on d alone, even when k
changes with n. Capacities near the full cube use the volume bound. -/
noncomputable section
open Real
namespace Liminal.Game

theorem lower_eventually {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/8) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k N : ℕ, 0 < k → k ≤ 2^n → 0 < N →
      (N:ℝ) ≤ n*(F (rate n k) - 6*d) → ¬ finishes n k N := by
  let e := d*(d*cost d)/4
  let A := -log ((1-(1-d))/2)
  let b := min (d/4) (log 2*e/A)
  have hd1 : d ≤ 1 := by linarith
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  have he : 0 < e := by unfold e; have := cost_pos hd; positivity
  have he' : e ≤ d := by
    have hh := mul_le_one₀ hd1 (cost_pos hd).le (cost_range ⟨hd.le,hd1⟩).2
    unfold e
    linarith [mul_le_of_le_one_right hd.le hh]
  have ha : 0 < A := neg_pos.mpr (log_neg (by linarith) (by linarith))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hb' : b ≤ d/4 := min_le_left _ _
  have hAb : A*b ≤ log 2*e := by
    rw [mul_comm,← le_div_iff₀ ha]
    exact min_le_right _ _
  obtain ⟨n₁,H₁⟩ := eventual_growth (mul_pos hl he) (1/e)
  obtain ⟨n₂,H₂⟩ := eventual_growth (by positivity : 0 < b^2/32) (2/d)
  refine ⟨max n₁ n₂,?_⟩
  intro n hn k N hk hkn hN bound
  obtain ⟨large₁,growth⟩ := H₁ n ((le_max_left _ _).trans hn)
  obtain ⟨large₂,tail⟩ := H₂ n ((le_max_right _ _).trans hn)
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity : 0 < 1/e) large₁
  have hn0 : 0 < n := by exact_mod_cast hn'
  have nd := (div_le_iff₀ hd).mp large₂
  have ne := (div_le_iff₀ he).mp large₁
  have nb : (n:ℝ)*b ≤ n*(d/4) := mul_le_mul_of_nonneg_left hb' hn'.le
  have ht : 0 ≤ b/16 := by positivity
  have ht' : b/16 ≤ 1/4 := by linarith
  rw [show (n:ℝ)*(b^2/32) = b/16*(n*b)-8*n*(b/16)^2 by ring] at tail
  obtain ⟨u,hu,hnear⟩ := near_optimal (rate_le hn0 hk hkn) hd
  have hmain : (N:ℝ) + n*(5*d) ≤ n*u.deadline 1 := by
    linarith [mul_lt_mul_of_pos_left hnear hn']
  have hdub : u.deadline 1 ≤ 1 := by
    apply le_trans (min_le_left _ _)
    linarith [mul_le_one₀ hu.1.2 hu.2.1.1 hu.2.1.2]
  have hN' : (N:ℝ) ≤ n := by linarith [mul_le_of_le_one_right hn'.le hdub]
  by_cases big : d ≤ u.score
  case neg =>
    rw [Block.deadline_one] at hmain
    apply volume_lower (r := n*b) hN ht ht' (by linarith)
    linarith [mul_lt_mul_of_pos_left (lt_of_not_ge big) hn']
  obtain ⟨v,hv,hp,loss⟩ := round_block hu hn0 ne
  have hq : (1-d) ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨L,hL,hlen,time,slack⟩ := length_choice hn0 hd hd' nd (tau_range hv hq)
  have hlen' : (L:ℝ) ≤ n := by exact_mod_cast hlen
  have budget : 4*e ≤ d*(1-rate n k) := by
    unfold e
    linarith [mul_le_mul_of_nonneg_left (score_budget hd hu big) hd.le]
  have cap := capacity_slack (N := N) hn0 hk (by exact_mod_cast hN') hd hd1 he budget hAb growth
  refine block_lower (r := n*b) hn0 hL hN hv hp hq.1 (by linarith) ht ht'
    (by positivity) (by linarith) cap ?_ ?_ time hd.le slack ?_
  · linarith
  · nlinarith
  · have hm := deadline_scale hv ⟨hd.le,hd1⟩
    linarith [mul_le_mul_of_nonneg_left loss hn'.le, mul_le_mul_of_nonneg_left hm hn'.le,
      mul_le_mul_of_nonneg_left he' hn'.le]

end Liminal.Game
