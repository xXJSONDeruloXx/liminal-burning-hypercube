import Liminal.Cover
import Liminal.Schedule
import Liminal.Finish

/-! Entropy subadditivity for the coordinate means of an actual reveal. -/
noncomputable section
open Real Finset
namespace Liminal.Game
variable {n : ℕ}

def uniform (α : Type) [Fintype α] (_ : α) : ℝ := (Fintype.card α : ℝ)⁻¹

theorem uniform_mass (α : Type) [Fintype α] [Nonempty α] : mass (uniform α) = 1 := by
  simp [uniform, mass]

theorem uniform_nonneg {α : Type} [Fintype α] (x : α) : 0 ≤ uniform α x := by
  unfold uniform
  positivity

def bit (x : Cube n) (i : Fin n) : ℝ := if x i then 1 else -1

@[simp] theorem bit_abs (x : Cube n) (i : Fin n) : |bit x i| = 1 := by
  unfold bit
  split <;> norm_num

def mean (A : Finset (Cube n)) (i : Fin n) :=
  avg (uniform A) (fun x => bit x.val i)

theorem mean_bound {A : Finset (Cube n)} (ha : A.Nonempty) (i : Fin n) :
    |mean A i| ≤ 1 := by
  letI : Nonempty A := ha.to_subtype
  exact avg_bounds uniform_nonneg (uniform_mass A) (by intro j; exact (bit_abs _ _).le)

private def count (A : Finset (Cube n)) (i : Fin n) (b : Bool) : ℝ :=
  ((A.filter (fun x => x i = b)).card : ℝ)

private lemma count_sum (A : Finset (Cube n)) (i : Fin n) (f : Bool → ℝ) :
    ∑ x ∈ A, f (x i) = count A i true * f true + count A i false * f false := by
  unfold count
  simp only [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases x i <;> simp

private lemma counts (A : Finset (Cube n)) (i : Fin n) :
    count A i true + count A i false = A.card := by
  simpa using (count_sum A i (fun _ => 1)).symm

private def prob (A : Finset (Cube n)) (i : Fin n) (b : Bool) := count A i b / A.card

private lemma prob_mean {A : Finset (Cube n)} (ha : A.Nonempty) (i : Fin n) :
    (1+mean A i)/2 = prob A i true := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  unfold mean avg uniform prob
  rw [Fintype.card_coe, ← mul_sum, ← sum_subtype A (fun _ => Iff.rfl) (fun x => bit x i)]
  unfold bit
  rw [count_sum A i (fun b => if b then 1 else -1)]
  simp only [if_true, Bool.false_eq_true, if_false]
  field_simp
  linarith [counts A i]

/-- Logarithms on both sides are natural. The joint law is uniform on A.
Its divergence from the product of its marginal laws is nonnegative. -/
theorem menu_entropy {A : Finset (Cube n)} (ha : A.Nonempty) :
    log A.card ≤ ∑ i, binEntropy ((1+mean A i)/2) := by
  have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have pn (i : Fin n) (b : Bool) : 0 ≤ prob A i b := by
    unfold prob count
    positivity
  have ps (i : Fin n) : prob A i true + prob A i false = 1 := by
    unfold prob
    rw [← add_div, counts, div_self hp.ne']
  have pp (x : Cube n) (hx : x ∈ A) (i : Fin n) : 0 < prob A i (x i) := by
    apply div_pos _ hp
    unfold count
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩
  let q (x : Cube n) := ∏ i, prob A i (x i)
  have total : ∑ x ∈ A, q x ≤ 1 := by
    have he : ∑ x, q x = 1 := by
      unfold q
      rw [← Fintype.prod_sum (prob A)]
      simp [ps]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ =>
      prod_nonneg (fun i _ => pn i (x i)))).trans he.le
  have kl (x : Cube n) (hx : x ∈ A) :
      log A.card + ∑ i, log (prob A i (x i)) ≤ A.card * q x - 1 := by
    have hq : 0 < q x := prod_pos (fun i _ => pp x hx i)
    have hl := log_le_sub_one_of_pos (mul_pos hp hq)
    rw [log_mul hp.ne' hq.ne'] at hl
    unfold q at hl
    rw [log_prod _ _ (fun i _ => (pp x hx i).ne')] at hl
    exact hl
  have col (i : Fin n) : ∑ x ∈ A, log (prob A i (x i)) =
      -(A.card : ℝ) * binEntropy ((1+mean A i)/2) := by
    rw [count_sum A i (fun b => log (prob A i b)), prob_mean ha, binEntropy,
      show 1-prob A i true = prob A i false by linarith [ps i], log_inv,log_inv]
    have ce (b : Bool) : count A i b = A.card * prob A i b :=
      (mul_div_cancel₀ _ hp.ne').symm
    rw [ce true,ce false]
    ring
  have hh := sum_le_sum kl
  rw [sum_add_distrib,sum_comm, sum_sub_distrib, ← mul_sum] at hh
  simp only [col, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at hh
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left total hp.le]

def rate (n k : ℕ) := log k / (n * log 2)

theorem menu_budget {A : Finset (Cube n)} (hn : 0 < n) (ha : A.Nonempty) :
    avg (uniform (Fin n)) (fun i => cost |mean A i|) ≤ 1-rate n A.card := by
  have hc (x : ℝ) : cost |x| = cost x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,cost_neg]
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [hc]
  simp only [avg, uniform, cost, rate, Fintype.card_fin, ← mul_sum, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one, div_eq_mul_inv, ← sum_mul]
  field_simp
  linarith [menu_entropy ha]

end Liminal.Game
