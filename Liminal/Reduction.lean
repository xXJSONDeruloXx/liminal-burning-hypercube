import Liminal.Entropy

/-! The two-block optimization and finite-distribution form of Lemma 4. -/
noncomputable section
open Set Finset Real
namespace Liminal
variable {ι : Type*} [Fintype ι]

def avg (w x : ι → ℝ) : ℝ := ∑ i, w i * x i
def mass (w : ι → ℝ) : ℝ := ∑ i, w i

structure Block where
  p : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Block.feasible (u : Block) (h : ℝ) : Prop :=
  u.p ∈ Set.Icc 0 1 ∧ u.a ∈ Set.Icc 0 1 ∧ u.b ∈ Set.Icc 0 1 ∧
  u.c ∈ Set.Icc 0 1 ∧ u.d ∈ Set.Icc 0 1 ∧
  u.p * cost u.a + (1-u.p) * cost u.c ≤ 1-h ∧
  u.p * cost u.b + (1-u.p) * cost u.d ≤ 1-h

def Block.score (u : Block) : ℝ :=
  min (u.p*u.a) (1-u.p + u.p*u.a*u.b + (1-u.p)*u.c*u.d)

/-- The five-parameter expression in equation (1), normalized to rounds per dimension. -/
def F (h : ℝ) := (1 + sSup {v | ∃ u : Block, u.feasible h ∧ u.score = v}) / 2

theorem score_le {u : Block} {h : ℝ} (hu : u.feasible h) :
    u.score ≤ 2 * F h - 1 := by
  have hb : BddAbove {v | ∃ b : Block, b.feasible h ∧ b.score = v} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b, ⟨hp,ha,_⟩,rfl⟩
    exact (min_le_left _ _).trans (mul_le_one₀ hp.2 ha.1 ha.2)
  have hh := le_csSup hb (show u.score ∈ {v | ∃ b : Block, b.feasible h ∧ b.score = v}
    from ⟨u,hu,rfl⟩)
  unfold F
  linarith

private lemma sum_div (x : ι → ℝ) (m : ℝ) : (∑ i, x i) / m = ∑ i, x i / m := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem rms (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ∈ Set.Icc 0 1) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, mass w * a^2 = avg w (fun i => x i ^ 2) ∧
      mass w * cost a ≤ avg w (fun i => cost (x i)) := by
  have hm : 0 ≤ mass w := sum_nonneg fun i _ => hw i
  rcases hm.eq_or_lt with hm|hm
  · have hz : ∀ i, w i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg (s := univ) (f := w) (fun j _ => hw j)).mp hm.symm i (mem_univ _)
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [mass, avg, hz], by simp [mass, avg, hz]⟩
  have hsq (i : ι) : x i ^ 2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [(hx i).1, (hx i).2]⟩
  let m := avg w (fun i => x i^2) / mass w
  have hm0 : 0 ≤ m := div_nonneg (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sq_nonneg _)) hm.le
  have hm1 : m ≤ 1 := by
    apply (div_le_one hm).mpr
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hsq i).2
  refine ⟨√m, ⟨sqrt_nonneg _, by nlinarith [Real.sq_sqrt hm0]⟩, ?_, ?_⟩
  · rw [Real.sq_sqrt hm0]
    exact mul_div_cancel₀ _ hm.ne'
  · have hw1 : ∑ i, w i / mass w = 1 := by
      rw [← sum_div]; exact div_self hm.ne'
    have hj := cost_sqrt_convex.map_sum_le (p := fun i => x i ^ 2)
      (fun i _ => div_nonneg (hw i) hm.le) hw1 (fun i _ => hsq i)
    have hx' (i : ι) : √(x i ^ 2) = x i := Real.sqrt_sq (hx i).1
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div, hx'] at hj
    rw [mul_comm, ← le_div_iff₀ hm]
    exact hj

theorem moment_le {w x y : ι → ℝ} {a b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : mass w * a^2 = avg w (fun i => x i ^ 2))
    (hy : mass w * b^2 = avg w (fun i => y i ^ 2)) :
    avg w (fun i => x i * y i) ≤ mass w * a * b := by
  have hh : avg w (fun i => x i * y i) ^ 2 ≤
      avg w (fun i => x i ^ 2) * avg w (fun i => y i ^ 2) := by
    unfold avg
    exact sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun i _ => by ring)
  rw [← hx, ← hy, show mass w * a^2 * (mass w * b^2) = (mass w * a * b)^2 by ring] at hh
  have hm : 0 ≤ mass w := sum_nonneg fun i _ => hw i
  exact le_of_sq_le_sq hh (by positivity)

/-- Splitting into the fractional events Z and 1-Z and taking RMS representatives.
This is Lemma 4 for every finite probability space, with arbitrary real weights. -/
theorem twoBlock (h : ℝ) (w x y z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : mass w = 1)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hy : ∀ i, y i ∈ Set.Icc 0 1)
    (hz : ∀ i, z i ∈ Set.Icc 0 1)
    (ex : avg w (fun i => cost (x i)) ≤ 1-h)
    (ey : avg w (fun i => cost (y i)) ≤ 1-h) :
    min (avg w (fun i => x i*z i)) (1-avg w z + avg w (fun i => x i*y i)) ≤ 2*F h-1 := by
  let u := fun i => w i*z i
  let v := fun i => w i*(1-z i)
  have hu : ∀ i, 0 ≤ u i := fun i => mul_nonneg (hw i) (hz i).1
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg (hw i) (sub_nonneg.mpr (hz i).2)
  have split (f : ι → ℝ) : avg w f = avg u f + avg v f := by
    unfold avg u v
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hv1 : mass v = 1-mass u := by
    rw [← hw1]
    unfold mass u v
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hp : mass u ∈ Set.Icc 0 1 :=
    ⟨sum_nonneg (fun i _ => hu i), sub_nonneg.mp
      (hv1 ▸ (show 0 ≤ mass v from sum_nonneg fun i _ => hv i))⟩
  obtain ⟨a,ha,ax,ac⟩ := rms u x hu hx
  obtain ⟨b,hb,by',bc⟩ := rms u y hu hy
  obtain ⟨c,hc,cx,cc⟩ := rms v x hv hx
  obtain ⟨d,hd,dy,dc⟩ := rms v y hv hy
  have hf : (Block.mk (mass u) a b c d).feasible h := by
    refine ⟨hp,ha,hb,hc,hd,?_,?_⟩
    · rw [split] at ex
      rw [hv1] at cc
      exact (add_le_add ac cc).trans ex
    · rw [split] at ey
      rw [hv1] at dc
      exact (add_le_add bc dc).trans ey
  apply le_trans _ (score_le hf)
  apply min_le_min
  · have m := moment_le (x := x) (y := fun _ => 1) hu ha.1 zero_le_one ax
      (by simp [avg, mass])
    simpa only [avg,u,one_mul,mul_one,mul_assoc,mul_comm,mul_left_comm] using m
  · have m := add_le_add (moment_le hu ha.1 hb.1 ax by') (moment_le hv hc.1 hd.1 cx dy)
    rw [hv1] at m
    rw [split (fun i => x i*y i)]
    change 1-mass u + _ ≤ 1-mass u + mass u*a*b + (1-mass u)*c*d
    rw [add_assoc]
    exact add_le_add_left m _

end Liminal
