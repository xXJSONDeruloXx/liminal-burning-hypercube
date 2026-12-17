import Liminal.AsymptoticLower

/-! The uniform first-order asymptotic for the discrete persistent game.
The dimension threshold is chosen before the capacity is quantified. -/
noncomputable section
open Real
namespace Liminal.Game

/-- Least positive number of rounds in which the Arsonist can guarantee completion. -/
def duration (n k : ℕ) := sInf {N | 0 < N ∧ finishes n k N}

theorem duration_spec {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ 2^n) :
    0 < duration n k ∧ finishes n k (duration n k) := by
  let x : ℝ := n * F (rate n k) + 2*(1:ℕ) + 2*(n/√(1:ℕ)) + 1
  have h : x ≤ (↑(⌈x⌉₊ + 1) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil x]
  exact Nat.sInf_mem (s := {N | 0 < N ∧ finishes n k N})
    ⟨_, Nat.succ_pos _, cube_upper hn hk hkn (m := 1) (by decide) (Nat.succ_pos _) h⟩

theorem upper_eventually {d : ℝ} (hd : 0 < d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 0 < k → k ≤ 2^n →
      (duration n k:ℝ) ≤ n*(F (rate n k) + 4*d) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((1/d)^2)
  have hm' : (0:ℝ) < m := lt_of_le_of_lt (sq_nonneg _) hm
  have hm0 : 0 < m := by exact_mod_cast hm'
  have hs : 1/d ≤ √m := by
    nlinarith [Real.sq_sqrt hm'.le, Real.sqrt_nonneg (m:ℝ)]
  have hs' := (div_le_iff₀ hd).mp hs
  obtain ⟨n₀,h₀⟩ := exists_nat_gt ((2*(m:ℝ)+3)/d)
  refine ⟨n₀,?_⟩
  intro n hn k hk hkn
  have h := h₀.trans_le (show (n₀:ℝ) ≤ n by exact_mod_cast hn)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) h
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hl := (div_lt_iff₀ hd).mp h
  have he : (n:ℝ)/√m ≤ n*d := by
    rw [div_le_iff₀ (sqrt_pos_of_pos hm')]
    linarith [mul_le_mul_of_nonneg_left hs' hn'.le]
  have hf : 0 ≤ F (rate n k) := by
    have hz : (Block.mk 0 0 0 0 0).feasible (rate n k) := by
      simp [Block.feasible,sub_nonneg.mpr (rate_le hn0 hk hkn)]
    have hh := score_le hz
    simp [Block.score] at hh
    linarith
  let x : ℝ := n * F (rate n k) + 2*m + 2*(n/√m) + 1
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : x ≤ (↑(⌈x⌉₊ + 1) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil x]
  have winN := cube_upper hn0 hk hkn hm0 (Nat.succ_pos _) hh
  have hu : duration n k ≤ ⌈x⌉₊ + 1 :=
    Nat.sInf_le (s := {N | 0 < N ∧ finishes n k N}) ⟨Nat.succ_pos _,winN⟩
  have hc := Nat.ceil_lt_add_one hx
  have hu' : (duration n k:ℝ) ≤ (⌈x⌉₊:ℝ)+1 := by exact_mod_cast hu
  unfold x at hc
  linarith

/-- Uniform convergence in the whole range of legal capacities.
Equivalently B(n,k) = n F(log₂(k)/n) + o(n), uniformly in k. -/
theorem uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 1 ≤ k → k ≤ 2^n →
      |(duration n k:ℝ)/n - F (rate n k)| < ε := by
  let d := min (ε/8) (1/8)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have he : 6*d < ε := by linarith [show d ≤ ε/8 from min_le_left _ _]
  obtain ⟨a,ha⟩ := lower_eventually hd (min_le_right _ _)
  obtain ⟨b,hb⟩ := upper_eventually hd
  refine ⟨max a b + 1,?_⟩
  intro n hn k hk hkn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  obtain ⟨hp,hw⟩ := duration_spec hn0 hk hkn
  have hlo : n*(F (rate n k) - 6*d) < (duration n k:ℝ) :=
    lt_of_not_ge fun h => ha n (by omega) k _ hk hkn hp h hw
  have hhi := hb n (by omega) k hk hkn
  apply abs_lt.mpr
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn']
    linarith [mul_lt_mul_of_pos_left he hn']
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
    linarith [mul_lt_mul_of_pos_left (show 4*d < ε by linarith) hn']

end Liminal.Game
