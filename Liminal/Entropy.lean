import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The information cost of a binary sign, measured in bits. -/
noncomputable section
open Set Real
namespace Liminal

def cost (x : ℝ) : ℝ := 1 - Real.binEntropy ((1+x)/2) / Real.log 2

private def odds (x : ℝ) := log ((1+x)/2) - log (1-(1+x)/2)

private theorem odds_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt odds (2 / (1-x^2)) x := by
  rcases hx with ⟨hx,hy⟩
  have h := ((hasDerivAt_id' x).const_add (1:ℝ)).div_const 2
  have h₀ : (1+x)/2 ≠ 0 := by linarith
  have h₁ : 1-(1+x)/2 ≠ 0 := by linarith
  have h₂ : 1-x^2 ≠ 0 := by nlinarith
  unfold odds
  convert (h.log h₀).sub ((h.const_sub 1).log h₁) using 1
  have h₃ : 1-x ≠ 0 := by linarith
  rw [show 1 - (1+x)/2 = (1-x)/2 by ring]
  field_simp
  ring

private theorem odds_convex : ConvexOn ℝ (Ico 0 1) odds := by
  have hc : ContinuousOn odds (Ico 0 1) := by
    intro x hx
    rcases hx with ⟨hx,hy⟩
    have h := ((hasDerivAt_id' x).const_add (1:ℝ)).div_const 2
    exact ((h.log (by dsimp; linarith)).sub
      ((h.const_sub 1).log (by dsimp; linarith))).continuousAt.continuousWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) hc
  · rw [interior_Ico]
    exact fun x hx => (odds_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro x hx y hy hxy
    rw [(odds_deriv hx).deriv, (odds_deriv hy).deriv]
    rcases hx with ⟨hx,hx'⟩
    rcases hy with ⟨hy,hy'⟩
    exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)

private theorem curvature {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => cost (√s)) ((odds (√x) / √x) / (4 * log 2)) x := by
  have h₀ := Real.sqrt_pos.2 hx.1
  have h₁ : √x < 1 := by nlinarith [Real.sq_sqrt hx.1.le, hx.2]
  have h := ((Real.hasDerivAt_sqrt hx.1.ne').const_add (1:ℝ)).div_const 2
  have he := Real.hasDerivAt_binEntropy (p := (1+√x)/2) (by linarith) (by linarith)
  unfold cost
  convert (((he.comp x h).div_const (log 2)).const_sub 1) using 1
  unfold odds
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

/-- The analytic convexity needed for the RMS reduction (Lemma 4). -/
theorem cost_sqrt_convex : ConvexOn ℝ (Icc 0 1) (fun s => cost (√s)) := by
  have hc : Continuous (fun s => cost (√s)) := by
    unfold cost
    exact continuous_const.sub ((Real.binEntropy_continuous.comp
      ((continuous_const.add Real.continuous_sqrt).div_const 2)).div_const _)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hc.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (curvature hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(curvature hx).deriv, (curvature hy).deriv]
    have hy' : √y < 1 := by nlinarith [Real.sq_sqrt hy.1.le, hy.2, Real.sqrt_nonneg y]
    have hs := Real.sqrt_le_sqrt hxy
    have hh := odds_convex.secant_mono (a := 0) (x := √x) (y := √y)
      ⟨le_rfl, zero_lt_one⟩ ⟨Real.sqrt_nonneg _, hs.trans_lt hy'⟩
      ⟨Real.sqrt_nonneg _, hy'⟩ (Real.sqrt_pos.2 hx.1).ne'
      (Real.sqrt_pos.2 hy.1).ne' hs
    have hz : odds 0 = 0 := by unfold odds; norm_num
    simp only [hz, sub_zero] at hh
    exact div_le_div_of_nonneg_right hh (by have := Real.log_pos (show (1:ℝ)<2 by norm_num); positivity)

end Liminal
