import Liminal.Upper

/-! Finite product laws and a simultaneous deviation bound by linear tilting. -/
noncomputable section
open Real Finset
namespace Liminal.Game
variable {n : ℕ}

def sgn (b : Bool) : ℝ := if b then 1 else -1
def coin (u : ℝ) (b : Bool) := (1 + u * sgn b)/2
def law (u : Fin n → ℝ) (x : Cube n) := ∏ i, coin (u i) (x i)

lemma coin_nn {u : ℝ} (hu : |u| ≤ 1) (b : Bool) : 0 ≤ coin u b := by
  cases b <;> simp [coin,sgn] <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]

lemma law_nn {u : Fin n → ℝ} (hu : ∀ i, |u i| ≤ 1) (x : Cube n) : 0 ≤ law u x :=
  prod_nonneg fun i _ => coin_nn (hu i) _

lemma total_law (u : Fin n → ℝ) : ∑ x, law u x = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun i => coin (u i))]
  apply prod_eq_one
  intro i _
  simp [coin,sgn]
  ring

private lemma tilt_log {z : ℝ} (hz : |z| ≤ 1/2) : z-2*z^2 ≤ log (1+z) := by
  have hp : 0 < 1+z := by linarith [(abs_le.mp hz).1]
  apply le_trans _ (one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ hp]
  nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1+2*z by linarith [(abs_le.mp hz).1])]

def gain (u f : Fin n → ℝ) (x : Cube n) := ∑ i, f i * (bit x i - u i)
def tilt (u f : Fin n → ℝ) (t : ℝ) (x : Cube n) :=
  ∏ i, (1 + t * (f i * (bit x i - u i)))

lemma tilted_total (u f : Fin n → ℝ) (t : ℝ) :
    ∑ x, law u x * tilt u f t x = 1 := by
  let g := fun (i : Fin n) b => coin (u i) b * (1 + t * (f i * (sgn b - u i)))
  have h (x : Cube n) : law u x * tilt u f t x = ∏ i, g i (x i) := by
    rw [law,tilt,← prod_mul_distrib]
    rfl
  simp only [h]
  rw [← Fintype.prod_sum g]
  apply prod_eq_one
  intro i _
  simp [g,coin,sgn]
  ring

lemma tilt_bound {u f : Fin n → ℝ} {t : ℝ} (hu : ∀ i, |u i| ≤ 1)
    (hf : ∀ i, |f i| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/4) (x : Cube n) :
    exp (t * gain u f x - 8*n*t^2) ≤ tilt u f t x := by
  let z := fun i => t * (f i * (bit x i - u i))
  have hz (i : Fin n) : |z i| ≤ 2*t := by
    unfold z
    rw [abs_mul,abs_of_nonneg ht,abs_mul,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ ht
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans
      ((abs_sub _ _).trans (by linarith [hu i,bit_abs x i]))
  have h (i : Fin n) : z i - 8*t^2 ≤ log (1+z i) := by
    apply le_trans _ (tilt_log (show |z i| ≤ 1/2 by linarith [hz i]))
    nlinarith [sq_le_sq' (abs_le.mp (hz i)).1 (abs_le.mp (hz i)).2]
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show ∑ i, z i = t * gain u f x by simp [z,gain,mul_sum],
    show (n:ℝ) * (8*t^2) = 8*n*t^2 by ring] at hs
  have hh := Real.exp_le_exp.mpr hs
  rw [Real.exp_sum] at hh
  have hp (i : Fin n) : exp (log (1+z i)) = 1+z i :=
    exp_log (by linarith [(abs_le.mp (hz i)).1])
  simp only [hp] at hh
  exact hh

/-- For any finite family of linear tests, failure at even one test is rare.
No independence between the tests is required. -/
theorem bad_weight {u : Fin n → ℝ} {t r : ℝ} (hu : ∀ i, |u i| ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) (J : Finset (Fin n → ℝ))
    (hj : ∀ f ∈ J, ∀ i, |f i| ≤ 1) (B : Finset (Cube n))
    (bad : ∀ x ∈ B, ∃ f ∈ J, r ≤ gain u f x) :
    (∑ x ∈ B, law u x) * exp (t*r - 8*n*t^2) ≤ J.card := by
  let w := fun x f => law u x * tilt u f t x
  have hw (x : Cube n) (f) (hf : f ∈ J) : 0 ≤ w x f :=
    mul_nonneg (law_nn hu x) ((exp_pos _).le.trans (tilt_bound hu (hj f hf) ht ht' x))
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ B, ∑ f ∈ J, w x f := by
      apply sum_le_sum
      intro x hx
      obtain ⟨f,hf,h⟩ := bad x hx
      apply le_trans _ (single_le_sum (fun g hg => hw x g hg) hf)
      exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (by gcongr)).trans
        (tilt_bound hu (hj f hf) ht ht' x)) (law_nn hu x)
    _ ≤ ∑ x, ∑ f ∈ J, w x f :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        sum_nonneg (fun f hf => hw x f hf)
    _ = _ := by
      rw [sum_comm]
      simp [w,tilted_total]

end Liminal.Game
