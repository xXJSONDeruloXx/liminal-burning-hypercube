import Liminal.BlockLower

noncomputable section
open Real
namespace Liminal.Game

lemma rate_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ 2^n) :
    rate n k ≤ 1 := by
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hx : (k:ℝ) ≤ 2^n := by exact_mod_cast hkn
  have hh := log_le_log hp hx
  rw [log_pow] at hh
  exact (div_le_one (by positivity : 0 < (n:ℝ)*log 2)).mpr hh

lemma eventual_growth {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → R ≤ n ∧ 8*((n:ℝ)+1) < exp (n*c) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max R (max 1 (100/c^2)))
  refine ⟨m,fun n hn => ?_⟩
  have h := hm.trans_le (show (m:ℝ) ≤ n by exact_mod_cast hn)
  obtain ⟨hr,h'⟩ := max_lt_iff.mp h
  obtain ⟨hn',hh⟩ := max_lt_iff.mp h'
  have h₁ := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hh
  have h₂ := mul_lt_mul_of_pos_left h₁ (by linarith : (0:ℝ) < n)
  have h₃ := add_one_le_exp ((n:ℝ)*c/2)
  have h₄ := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)*c/2+1) h₃ 2
  rw [sq (exp _), ← exp_add, add_halves] at h₄
  refine ⟨hr.le,?_⟩
  linarith [show (0:ℝ) < n*c by positivity]

lemma capacity_slack {N n k : ℕ} {d e b A : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hN : N ≤ n)
    (hd : 0 < d) (hd' : d ≤ 1) (he : 0 < e)
    (budget : 4*e ≤ d*(1-rate n k)) (hb : A*b ≤ log 2*e)
    (growth : 8*((n:ℝ)+1) < exp (n*(log 2*e))) :
    ((N*k:ℕ):ℝ) * exp (A*(n*b)-n*log 2*(1-(1-d)^2*(1-(rate n k-e)))) ≤ 1/2 := by
  let h := rate n k
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hh : 0 ≤ 1-h := by
    by_contra! h'
    have hi := mul_neg_of_pos_of_neg hd h'
    change 4*e ≤ d*(1-h) at budget
    linarith
  have hj : (1-d)^2 ≤ 1-d := by nlinarith
  have ha : h+3*e ≤ 1-(1-d)^2*(1-(h-e)) := by
    change 4*e ≤ d*(1-h) at budget
    linarith [mul_le_mul_of_nonneg_right hj (show 0 ≤ 1-(h-e) by linarith),
      mul_nonneg hd.le he.le]
  have eq : (n:ℝ)*log 2*h = log k := mul_div_cancel₀ _ (mul_pos hn' hl).ne'
  have hh' : log k + (A*(n*b)-n*log 2*(1-(1-d)^2*(1-(h-e)))) ≤ -(n*(log 2*e)) := by
    linarith [mul_le_mul_of_nonneg_left ha (mul_pos hn' hl).le,
      mul_le_mul_of_nonneg_left hb hn'.le,show 0 < (n:ℝ)*log 2*e by positivity]
  rw [Nat.cast_mul,mul_assoc,← exp_log hp,← exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh') (Nat.cast_nonneg N))
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [show (N:ℝ) ≤ n by exact_mod_cast hN]

lemma length_choice {n : ℕ} {τ d : ℝ} (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ 1/8)
    (large : 2 ≤ n*d) (ht : τ ∈ Set.Icc (1/2:ℝ) 1) :
    ∃ L : ℕ, 0 < L ∧ L ≤ n ∧ (L:ℝ)/n + d/2 ≤ τ ∧ τ ≤ (L:ℝ)/n + d := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let L := ⌊n*(τ-d/2)⌋₊
  have hh : (L:ℝ) ≤ n*(τ-d/2) :=
    Nat.floor_le (mul_nonneg hn'.le (by linarith [ht.1]))
  have hi : n*(τ-d/2) < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : (0:ℝ) < L := by
    linarith [mul_le_mul_of_nonneg_left (show d ≤ τ-d/2 by linarith [ht.1]) hn'.le]
  have hle : (L:ℝ) ≤ n := hh.trans (mul_le_of_le_one_right hn'.le (by linarith [ht.2]))
  refine ⟨L,by exact_mod_cast hp,by exact_mod_cast hle,?_,?_⟩
  · rw [← le_sub_iff_add_le, div_le_iff₀ hn']
    linarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ hn']
    linarith

end Liminal.Game
