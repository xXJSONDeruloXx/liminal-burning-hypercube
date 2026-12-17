import Liminal.Reduction
import Mathlib.Tactic.LinearCombination

/-! The continuous schedule in Section 5, before rounding to Hamming layers. -/
noncomputable section
open Set Real
namespace Liminal

@[simp] theorem cost_zero : cost 0 = 0 := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  unfold cost
  rw [show (1+(0:ℝ))/2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv,
    div_self hl.ne', sub_self]

@[simp] theorem cost_neg (x : ℝ) : cost (-x) = cost x := by
  unfold cost
  rw [show (1 + -x)/2 = 1 - (1+x)/2 by ring, Real.binEntropy_one_sub]

theorem cost_scale {q x : ℝ} (hq : q ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    cost (q*x) ≤ q^2 * cost x := by
  have cv := cost_sqrt_convex.2
  have hh := cv (x := x^2) (y := 0)
    ⟨sq_nonneg _,by nlinarith [hx.1,hx.2]⟩ ⟨le_rfl,zero_le_one⟩
    (a := q^2) (b := 1-q^2) (sq_nonneg _) (by nlinarith [hq.1,hq.2]) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sqrt_zero, cost_zero,
    ← mul_pow, Real.sqrt_sq hx.1, Real.sqrt_sq (mul_nonneg hq.1 hx.1)] at hh
  exact hh

def mix (s x y : ℝ) := (1-s)*x + s*y

theorem mix_le {s x y z : ℝ} (hs : s ∈ Icc 0 1) (hx : x ≤ z) (hy : y ≤ z) :
    mix s x y ≤ z := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hx),
    mul_nonneg hs.1 (sub_nonneg.mpr hy)]

theorem le_mix {s x y z : ℝ} (hs : s ∈ Icc 0 1) (hx : z ≤ x) (hy : z ≤ y) :
    z ≤ mix s x y := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hx),
    mul_nonneg hs.1 (sub_nonneg.mpr hy)]

theorem cost_mix {s x y : ℝ} (hs : s ∈ Icc 0 1) (hx : x ∈ Icc (-1) 1)
    (hy : y ∈ Icc (-1) 1) : cost (mix s x y) ≤ mix s (cost x) (cost y) := by
  have cv := Real.strictConcave_binEntropy.concaveOn.2
  have hh := cv (x := (1+x)/2) (y := (1+y)/2)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1],by linarith [hy.2]⟩
    (a := 1-s) (b := s) (by linarith [hs.2]) hs.1 (by ring)
  simp only [smul_eq_mul] at hh
  rw [show (1-s)*((1+x)/2)+s*((1+y)/2) = (1+mix s x y)/2 by unfold mix; ring] at hh
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  unfold cost
  simp only [mix] at hh ⊢
  field_simp
  linarith

/-- Signed mean in a block as the reveal moves from +x to -y. -/
def path (q s x y : ℝ) := mix s (q*x) (-(q*y))

theorem path_cost {q s x y : ℝ} (hq : q ∈ Icc 0 1) (hs : s ∈ Icc 0 1)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    cost (path q s x y) ≤ q^2 * mix s (cost x) (cost y) := by
  have ha : q*x ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [mul_nonneg hq.1 hx.1],mul_le_one₀ hq.2 hx.1 hx.2⟩
  have hb : -(q*y) ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [mul_le_one₀ hq.2 hy.1 hy.2], by linarith [mul_nonneg hq.1 hy.1]⟩
  refine (cost_mix hs ha hb).trans ?_
  rw [cost_neg]
  unfold mix
  linarith [mul_le_mul_of_nonneg_left (cost_scale hq hx) (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left (cost_scale hq hy) hs.1]

namespace Block

def budget (u : Block) (q s : ℝ) :=
  u.p*cost (path q s u.a u.b)+(1-u.p)*cost (path q s u.c u.d)

theorem budget_bound {u : Block} {h q s : ℝ} (hu : u.feasible h)
    (hq : q ∈ Icc 0 1) (hs : s ∈ Icc 0 1) : u.budget q s ≤ q^2*(1-h) := by
  obtain ⟨hp,ha,hb,hc,hd,hx,hy⟩ := hu
  have hi := mul_le_mul_of_nonneg_left (mix_le hs hx hy) (sq_nonneg q)
  have hj := mul_le_mul_of_nonneg_left (path_cost hq hs ha hb) hp.1
  have hk := mul_le_mul_of_nonneg_left (path_cost hq hs hc hd) (sub_nonneg.mpr hp.2)
  unfold budget
  unfold mix at hi hj hk
  linarith

def tau (u : Block) (q : ℝ) := (1 + q^2*(u.p*u.a*u.b+(1-u.p)*u.c*u.d))/2

def separation (u : Block) (q s t : ℝ) :=
  (1 - (u.p*path q s u.a u.b*path q t u.a u.b +
        (1-u.p)*path q s u.c u.d*path q t u.c u.d))/2

private theorem diag_bound {p a c q : ℝ} (hp : p ∈ Icc 0 1) (ha : a ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) : (1-q^2)/2 ≤ (1-q^2*(p*a^2+(1-p)*c^2))/2 := by
  have he := mix_le (s := p) hp (show c^2 ≤ 1 by nlinarith [hc.1,hc.2])
    (show a^2 ≤ 1 by nlinarith [ha.1,ha.2])
  unfold mix at he
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg q)]

/-- Equation (3), allowing an earlier reveal s saved until time r. -/
theorem separation_bound {u : Block} {h q s t r L ε : ℝ} (hu : u.feasible h)
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (hsr : s ≤ r)
    (hL : 0 ≤ L) (hτ : L + ε ≤ u.tau q) (hq : ε ≤ (1-q^2)/2) :
    (t-r)*L + ε ≤ u.separation q s t := by
  obtain ⟨hp,ha,hb,hc,hd,_,_⟩ := hu
  have hl := hq.trans (diag_bound hp ha hc)
  have hr := hq.trans (diag_bound hp hb hd)
  have h₀ := le_mix ht hl (show ε ≤ u.tau q - L by linarith)
  have h₁ := le_mix ht (show ε ≤ u.tau q + L by linarith) hr
  have hh := le_mix hs h₀ h₁
  have hid : u.separation q s t - (t-s)*L =
      mix s (mix t ((1-q^2*(u.p*u.a^2+(1-u.p)*u.c^2))/2) (u.tau q-L))
        (mix t (u.tau q+L) ((1-q^2*(u.p*u.b^2+(1-u.p)*u.d^2))/2)) := by
    unfold separation path mix tau
    ring
  rw [← hid] at hh
  linarith [mul_le_mul_of_nonneg_right hsr hL]

/-- Mean distance to a target with negative first block and fair second block. -/
def target (u : Block) (q s : ℝ) := (1+u.p*path q s u.a u.b)/2

def deadline (u : Block) (q : ℝ) :=
  min ((1+u.p*(q*u.a))/2) (u.tau q + (1-u.p)/2)

theorem deadline_one (u : Block) : u.deadline 1 = (1+u.score)/2 := by
  unfold deadline score tau
  rw [min_def, min_def]
  split_ifs <;> linarith

/-- The target remains distant from each menu source, even when its use is delayed. -/
theorem target_bound {u : Block} {h q s r L ε : ℝ} (hu : u.feasible h)
    (hq : q ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hsr : s ≤ r)
    (hL : 0 ≤ L) (he : 0 ≤ ε) (ht : u.tau q ≤ L+ε) :
    u.deadline q - ε ≤ u.target q s + r*L := by
  have hi : u.deadline q ≤ (1+u.p*(q*u.a))/2 := min_le_left _ _
  have hj : u.deadline q ≤ u.tau q+(1-u.p)/2 := min_le_right _ _
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_one₀ hq.2 hu.2.2.1.1 hu.2.2.1.2) hu.1.1
  have hh := le_mix hs (show u.deadline q-ε ≤ (1+u.p*(q*u.a))/2 by linarith)
    (show u.deadline q-ε ≤ (1+u.p*(-(q*u.b)))/2+L by linarith)
  unfold target path mix
  unfold mix at hh
  linarith [mul_le_mul_of_nonneg_right hsr hL]

/-- For sources after the schedule, only the fair second block is needed. -/
theorem late_bound (u : Block) {q r L ε d : ℝ} (hr : L ≤ r)
    (ht : u.tau q ≤ L+ε) (hd : (1-u.p)/2 ≤ d) :
    u.deadline q - ε ≤ d+r := by
  have hj : u.deadline q ≤ u.tau q+(1-u.p)/2 := min_le_right _ _
  linarith

end Block
end Liminal
