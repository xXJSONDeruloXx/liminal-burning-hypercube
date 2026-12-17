import Liminal.Main

/-! Continuity at the endpoints as well as the interior, and convergence
along every sequence of capacities with a limiting exponential rate. -/
noncomputable section
open Real Filter Topology
namespace Liminal

theorem half_le_F {h : ℝ} (hh : h ≤ 1) : 1/2 ≤ F h := by
  have hz : (Block.mk 0 0 0 0 0).feasible h := by
    simp [Block.feasible,sub_nonneg.mpr hh]
  have hs := score_le hz
  simp [Block.score] at hs
  linarith

private theorem adjust {u : Block} {x y d : ℝ} (hu : u.feasible x)
    (hd : 0 < d) (hd' : d ≤ 1) (h : y-x ≤ d*(d*cost d)) (big : d ≤ u.score) :
    u.deadline (1-d) ≤ F y := by
  have margin := score_budget hd hu big
  have hq : 1-d ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have loss : (1-d)^2 * (1-x) ≤ 1-y := by
    have ht := mul_le_mul_of_nonneg_left margin hd.le
    have he : 0 ≤ 1-x := (mul_nonneg hd.le (cost_pos hd).le).trans margin
    linarith [mul_le_mul_of_nonneg_right (show (1-d)^2 ≤ 1-d by nlinarith) he]
  let v : Block := ⟨u.p,(1-d)*u.a,(1-d)*u.b,(1-d)*u.c,(1-d)*u.d⟩
  have hv : v.feasible y := by
    obtain ⟨hp,ha,hb,hc,he,hx,hy⟩ := hu
    have box {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) : (1-d)*a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hq.1 ha.1,mul_le_one₀ hq.2 ha.1 ha.2⟩
    have scale {a c : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
        (hh : u.p*cost a + (1-u.p)*cost c ≤ 1-x) :
        u.p*cost ((1-d)*a) + (1-u.p)*cost ((1-d)*c) ≤ 1-y := by
      linarith [mul_le_mul_of_nonneg_left (cost_scale hq ha) hp.1,
        mul_le_mul_of_nonneg_left (cost_scale hq hc) (sub_nonneg.mpr hp.2),
        mul_le_mul_of_nonneg_left hh (sq_nonneg (1-d))]
    exact ⟨hp,box ha,box hb,box hc,box he,scale ha hc hx,scale hb he hy⟩
  have eq : u.deadline (1-d) = v.deadline 1 := by
    simp only [Block.deadline,Block.tau,v,one_mul]
    congr 1
    ring
  rw [eq,Block.deadline_one]
  linarith [score_le hv]

theorem modulus {x y d : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (h : |x-y| ≤ d*(d*cost d)) : |F x-F y| < 2*d := by
  have step {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hh : b-a ≤ d*(d*cost d)) :
      F a < F b + 2*d := by
    obtain ⟨u,hu,hnear⟩ := near_optimal ha hd
    by_cases big : d ≤ u.score
    · linarith [deadline_scale hu ⟨hd.le,hd'⟩, adjust hu hd hd' hh big]
    · rw [Block.deadline_one] at hnear
      linarith [half_le_F hb]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  exact abs_lt.mpr ⟨by linarith [step hy hx h₂],by linarith [step hx hy (by linarith)]⟩

namespace Game

/-- The limiting statement in Theorem 3. -/
theorem limit_of_rate (k : ℕ → ℕ) (hk : ∀ n : ℕ, 1 ≤ k n ∧ k n ≤ 2^n)
    {h : ℝ} (hh : h ≤ 1) (rate_limit : Tendsto (fun n => rate n (k n)) atTop (𝓝 h)) :
    Tendsto (fun n : ℕ => (duration n (k n):ℝ)/n) atTop (𝓝 (F h)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := min (ε/4) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  have he : 2*d ≤ ε/2 := by linarith [show d ≤ ε/4 from min_le_left _ _]
  obtain ⟨m,hm⟩ := uniform_asymptotic (ε/2) (by positivity)
  have hc := Metric.tendsto_nhds.mp rate_limit (d*(d*cost d))
    (mul_pos hd (mul_pos hd (cost_pos hd)))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (1:ℕ),hc] with n hn hn1 hr
  rw [Real.dist_eq] at hr ⊢
  have h₁ := hm n hn _ (hk n).1 (hk n).2
  have h₂ := modulus (rate_le hn1 (hk n).1 (hk n).2) hh hd (min_le_right _ _) hr.le
  exact (abs_sub_le _ (F (rate n (k n))) _).trans_lt (by linarith)

end Game
end Liminal
