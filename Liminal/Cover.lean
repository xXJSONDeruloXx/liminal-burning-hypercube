import Liminal.Minimax

/-! Upper-bound covering step, including the passage from average to uniform bounds. -/
noncomputable section
open Set Real
namespace Liminal
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def dist (w x v : ι → ℝ) := (1 - avg w (fun i => x i * v i)) / 2

theorem dist_mean (w x : ι → ℝ) (p : κ → ℝ) (hp : mass p = 1) (v : κ → ι → ℝ) :
    avg p (fun j => dist w x (v j)) =
      dist w x (fun i => avg p (fun j => v j i)) := by
  unfold dist avg
  have sdiv (f : κ → ℝ) : (∑ i, f i / 2) = (∑ i, f i) / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [← mul_div_assoc, mul_sub, mul_one, Finset.sum_sub_distrib,
    sdiv, Finset.mul_sum]
  unfold mass at hp
  rw [hp, Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem avg_bounds {p : κ → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : mass p = 1)
    {v : κ → ℝ} (hv : ∀ j, |v j| ≤ 1) : |avg p v| ≤ 1 := by
  unfold avg
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← hp1]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (hp j)]
  exact mul_le_of_le_one_right (hp j) (hv j)

theorem avg_strict {p f : κ → ℝ} {c : ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : mass p = 1)
    (hf : ∀ j, c < f j) : c < avg p f := by
  have hex : ∃ j, 0 < p j := by
    by_contra! hnp
    have hle : mass p ≤ 0 := Finset.sum_nonpos (fun i _ => hnp i)
    linarith
  obtain ⟨j,hpos⟩ := hex
  have hj := Finset.mem_univ j
  calc
    c = ∑ i, p i*c := by rw [← Finset.sum_mul]; change c = mass p * c; rw [hp1,one_mul]
    _ < _ := Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i).le (hp i))
      ⟨j,hj,mul_lt_mul_of_pos_left (hf j) hpos⟩

/-- Equation (2). Here y may be any feasible challenger, in particular the maximizer.
The family v can list all vertices remaining beyond the proposed deadline. -/
theorem cover {h : ℝ} (w x y : ι → ℝ) (v : κ → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : mass w = 1)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, y i ∈ Icc 0 1)
    (ex : avg w (fun i => cost |x i|) ≤ 1-h)
    (ey : avg w (fun i => cost (y i)) ≤ 1-h)
    (hv : ∀ j i, |v j i| ≤ 1) (far : ∀ j, F h < dist w x (v j)) :
    ∃ c : ι → ℝ, (∀ i, |c i| ≤ 1) ∧
      ∀ j, dist w c (v j) + (1+avg w (fun i => |x i| * y i))/2 ≤ F h := by
  let τ := (1+avg w (fun i => |x i| * y i))/2
  let box : Set (ι → ℝ) := Icc (fun _ => -1) (fun _ => 1)
  let rows := fun (c : ι → ℝ) (j : κ) => dist w c (v j)
  have cb : Convex ℝ box := convex_Icc _ _
  have cr : Convex ℝ (rows '' box) := by
    rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ a b ha hb hab
    refine ⟨_, cb hc hd ha hb hab, ?_⟩
    ext j
    simp only [rows, Pi.smul_apply, Pi.add_apply, smul_eq_mul, dist, avg, add_mul,
      mul_add, Finset.sum_add_distrib]
    have hlin (r : ι → ℝ) (s : ℝ) :
        ∑ i, w i * (s * r i * v j i) = s * ∑ i, w i * (r i * v j i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, hlin]
    linarith
  have ck : IsCompact (rows '' box) := by
    apply (show IsCompact box from isCompact_Icc).image
    unfold rows dist avg
    fun_prop
  have ne : (rows '' box).Nonempty := by
    refine ⟨_, Set.mem_image_of_mem _ (show (fun _ => (0:ℝ)) ∈ box from ?_)⟩
    exact ⟨fun _ => by norm_num,fun _ => by norm_num⟩
  have good (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : mass p = 1) :
      ∃ r ∈ rows '' box, avg p r ≤ F h - τ := by
    let u := fun i => avg p (fun j => v j i)
    have hd : F h < dist w x u := by
      have H := avg_strict hp hp1 far
      rw [dist_mean w x p hp1 v] at H
      exact H
    have hz (i : ι) : |u i| ∈ Icc (0:ℝ) 1 :=
      ⟨abs_nonneg _,avg_bounds hp hp1 (fun j => hv j i)⟩
    have hh := twoBlock h w (fun i => |x i|) y (fun i => |u i|) hw hw1
      (fun i => ⟨abs_nonneg _,hx i⟩) hy hz ex ey
    have he : -avg w (fun i => x i*u i) ≤ avg w (fun i => |x i| * |u i|) := by
      unfold avg
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_neg]
      simp only [← abs_mul]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hw i)
    unfold dist at hd
    have hb := (min_le_iff.mp hh).resolve_left (by linarith)
    let c := fun i => if u i < 0 then (-1:ℝ) else 1
    have hc : c ∈ box := by
      constructor <;> intro i <;> unfold c <;> split <;> norm_num
    refine ⟨_, ⟨c,hc,rfl⟩, ?_⟩
    unfold rows
    rw [dist_mean w c p hp1 v]
    have eq : (fun i => c i*u i) = (fun i => |u i|) := by
      ext i
      unfold c
      split
      · rw [neg_one_mul, abs_of_neg (by assumption)]
      · rw [one_mul, abs_of_nonneg (by linarith)]
    change dist w c u ≤ F h - τ
    unfold dist τ
    rw [eq]
    linarith
  obtain ⟨_,⟨c,hc,rfl⟩,H⟩ := simultaneous cr ck ne good
  exact ⟨c, fun i => abs_le.mpr ⟨hc.1 i,hc.2 i⟩, fun j => le_sub_iff_add_le.mp (H j)⟩

end Liminal
