import Liminal.Menu

/-! A deterministic approximation lemma for both lists of planned ignitions.
At each step a linear objective chooses a vertex with nonpositive cross term. -/
noncomputable section
open Real Finset
namespace Liminal.Game
variable {n : ℕ}

def Error (c : Fin n → ℝ) (a : ℕ → Cube n) (m : ℕ) (i : Fin n) :=
  ∑ j ∈ range m, (bit (a j) i - c i)

def Oracle (A : Finset (Cube n)) (c : Fin n → ℝ) :=
  ∀ r : Fin n → ℝ, ∃ x ∈ A, ∑ i, r i * (bit x i - c i) ≤ 0

theorem menu_oracle {A : Finset (Cube n)} (ha : A.Nonempty) : Oracle A (mean A) := by
  letI : Nonempty A := ha.to_subtype
  intro r
  by_contra! bad
  have ht := avg_strict (p := uniform A) (c := 0)
    (f := fun x => ∑ i, r i * (bit x.val i - mean A i))
    uniform_nonneg (uniform_mass A) (fun x => bad _ x.property)
  unfold avg at ht
  simp only [Finset.mul_sum] at ht
  rw [Finset.sum_comm] at ht
  refine (lt_irrefl (0:ℝ)) (ht.trans_eq (sum_eq_zero ?_))
  intro i _
  simp only [mul_sub, sum_sub_distrib]
  have swap (x : A) (v : ℝ) : uniform A x * (r i * v) = r i * (uniform A x * v) := by ring
  simp only [swap, ← mul_sum, ← sum_mul]
  change r i * mean A i - r i * (mass (uniform A) * mean A i) = 0
  rw [uniform_mass,one_mul,sub_self]

theorem cube_oracle {c : Fin n → ℝ} (hc : ∀ i, |c i| ≤ 1) : Oracle univ c := by
  intro r
  refine ⟨fun i => decide (r i < 0),mem_univ _,sum_nonpos ?_⟩
  intro i _
  have h := abs_le.mp (hc i)
  simp only [bit, decide_eq_true_eq]
  split
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [h.1])
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [h.2])

theorem approximate {A : Finset (Cube n)} {c : Fin n → ℝ} (hc : ∀ i, |c i| ≤ 1)
    (ho : Oracle A c) (m : ℕ) :
    ∃ a : ℕ → Cube n, (∀ j, a j ∈ A) ∧ ∑ i, Error c a m i ^ 2 ≤ 4*n*m := by
  induction m with
  | zero =>
    obtain ⟨x,hx,_⟩ := ho (fun _ => 0)
    exact ⟨fun _ => x, fun _ => hx, by simp [Error]⟩
  | succ m ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨x,hx,h⟩ := ho (Error c a m)
    let b := fun j => if j = m then x else a j
    refine ⟨b,fun j => by unfold b; split <;> simp [hx,ha],?_⟩
    have e (i : Fin n) : Error c b (m+1) i = Error c a m i + (bit x i - c i) := by
      unfold Error
      rw [sum_range_succ]
      congr 1
      · apply sum_congr rfl
        intro j hj
        simp [b,(mem_range.mp hj).ne]
      · simp [b]
    have step (i : Fin n) : Error c b (m+1) i ^ 2 ≤
        Error c a m i ^ 2 + 2 * (Error c a m i * (bit x i - c i)) + 4 := by
      rw [e]
      have ht : |bit x i - c i| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [bit_abs x i,hc i])
      nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]
    have hs := sum_le_sum (s := univ) (fun i _ => step i)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    push_cast
    linarith

theorem scaled_dist (hn : 0 < n) (c : Fin n → ℝ) (x : Cube n) :
    (n:ℝ)*dist (uniform (Fin n)) c (bit x) = (n - ∑ i, c i * bit x i)/2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [dist, avg, uniform, Fintype.card_fin, ← mul_sum]
  field_simp

theorem bit_hamming (x y : Cube n) :
    2*(hamming x y : ℝ) = n - ∑ i, bit x i * bit y i := by
  have he : (n : ℝ) = ∑ _i : Fin n, (1:ℝ) := by simp
  unfold hamming
  rw [← sum_boole, he, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold bit
  cases x i <;> cases y i <;> norm_num

/-- One list works for all potential targets at once. -/
theorem sample {A : Finset (Cube n)} {c : Fin n → ℝ} {m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hc : ∀ i, |c i| ≤ 1) (ho : Oracle A c) :
    ∃ a : ℕ → Cube n, (∀ j, a j ∈ A) ∧ ∀ x : Cube n, ∃ j < m,
      (hamming (a j) x : ℝ) ≤ n*dist (uniform (Fin n)) c (bit x) + n/√m := by
  obtain ⟨a,ha,he⟩ := approximate hc ho m
  refine ⟨a,ha,fun x => ?_⟩
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hsp := sqrt_pos_of_pos hmp
  have cs : (∑ i, Error c a m i * bit x i)^2 ≤
      (∑ i, Error c a m i ^ 2) * ∑ i, bit x i ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun i _ => sq_nonneg _)
      (fun i _ => sq_nonneg _) (fun i _ => by ring)
  have bs (i : Fin n) : bit x i ^ 2 = 1 := by rw [← sq_abs, bit_abs,one_pow]
  simp only [bs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one] at cs
  have lb : -(∑ i, Error c a m i * bit x i) ≤ 2*n*√m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq,mul_pow,Real.sq_sqrt hmp.le]
    exact cs.trans ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)).trans (by ring_nf; exact le_rfl))
  by_contra! hall
  have hh := sum_lt_sum_of_nonempty (s := range m) (nonempty_range_iff.mpr hm.ne')
    (fun j hj => mul_lt_mul_of_pos_left (hall j (mem_range.mp hj)) (show (0:ℝ) < 2 by norm_num))
  simp only [scaled_dist hn, bit_hamming, sum_const, card_range, nsmul_eq_mul,
    sum_sub_distrib] at hh
  have eq : ∑ i, Error c a m i * bit x i =
      (∑ j ∈ range m, ∑ i, bit (a j) i * bit x i) - m * ∑ i, c i * bit x i := by
    simp only [Error, sum_mul, sub_mul, sum_sub_distrib, sum_const,card_range,nsmul_eq_mul]
    rw [sum_comm, mul_sum]
    simp only [mul_assoc]
  rw [eq] at lb
  have div : (m:ℝ) * (n/√m) = n * √m := by
    field_simp
    rw [Real.sq_sqrt hmp.le]
  linarith
end Liminal.Game
