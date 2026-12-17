import Liminal.BlockLower

/-! Uniform slack for a schedule, including rounding its block size. -/
noncomputable section
open Real Set
namespace Liminal
variable {u : Block} {h d : ℝ}

lemma cost_range {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : cost x ∈ Icc (0:ℝ) 1 := by
  have hl := log_pos (show (1:ℝ)<2 by norm_num)
  unfold cost
  exact ⟨sub_nonneg.mpr ((div_le_one hl).mpr binEntropy_le_log_two),
    sub_le_self _ (div_nonneg (binEntropy_nonneg (by linarith [hx.1])
      (by linarith [hx.2])) hl.le)⟩

lemma cost_pos (hd : 0 < d) : 0 < cost d := by
  unfold cost
  apply sub_pos.mpr
  rw [div_lt_one (log_pos (by norm_num : (1:ℝ)<2))]
  exact binEntropy_lt_log_two.mpr (by norm_num; linarith)

lemma cost_increasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    cost x ≤ cost y := by
  unfold cost
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<2)).le
  apply binEntropy_strictAntiOn.antitoneOn <;> first | constructor <;> norm_num <;> linarith | linarith

lemma score_budget (hd : 0 < d) (hu : u.feasible h) (big : d ≤ u.score) :
    d*cost d ≤ 1-h := by
  obtain ⟨hp,ha,_,hc,_,hx,_⟩ := hu
  have he : d ≤ u.p * u.a := big.trans (min_le_left _ _)
  have hp' := he.trans (mul_le_of_le_one_right hp.1 ha.2)
  have ha' := he.trans (mul_le_of_le_one_left ha.1 hp.2)
  have hh := mul_le_mul hp' (cost_increasing hd.le ha' ha.2) (cost_pos hd).le hp.1
  linarith [mul_nonneg (sub_nonneg.mpr hp.2) (cost_range hc).1]

lemma near_optimal (hh : h ≤ 1) (hd : 0 < d) :
    ∃ v : Block, v.feasible h ∧ F h - d < v.deadline 1 := by
  let S := {z | ∃ b : Block, b.feasible h ∧ b.score = z}
  have ne : S.Nonempty := by
    refine ⟨_,⟨0,0,0,0,0⟩,?_,rfl⟩
    simp [Block.feasible,sub_nonneg.mpr hh]
  have hh' : sSup S - d < sSup S := by linarith
  obtain ⟨v,⟨b,hb,rfl⟩,hv⟩ := exists_lt_of_lt_csSup ne hh'
  refine ⟨b,hb,?_⟩
  rw [Block.deadline_one]
  change (1+sSup S)/2 - d < _
  linarith

lemma tau_range (hu : u.feasible h) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    u.tau q ∈ Icc (1/2:ℝ) 1 := by
  obtain ⟨hp,ha,hb,hc,hd,_⟩ := hu
  have hi := mul_nonneg (mul_nonneg hp.1 ha.1) hb.1
  have hj := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hc.1) hd.1
  have hm := mix_le hp (mul_le_one₀ hc.2 hd.1 hd.2) (mul_le_one₀ ha.2 hb.1 hb.2)
  unfold mix at hm
  have he := mul_le_one₀ (show q^2 ≤ 1 by nlinarith [hq.1,hq.2]) (add_nonneg hi hj)
    (show u.p*u.a*u.b+(1-u.p)*u.c*u.d ≤ 1 by linarith)
  unfold Block.tau
  constructor <;> linarith [mul_nonneg (sq_nonneg q) (add_nonneg hi hj)]

lemma deadline_scale (hu : u.feasible h) (hd : d ∈ Icc (0:ℝ) 1) :
    u.deadline 1 - d ≤ u.deadline (1-d) := by
  obtain ⟨hp,ha,hb,hc,he,_⟩ := hu
  have hm := mix_le hp (mul_le_one₀ hc.2 he.1 he.2) (mul_le_one₀ ha.2 hb.1 hb.2)
  unfold mix at hm
  have h1 := mul_le_of_le_one_right hd.1 (mul_le_one₀ hp.2 ha.1 ha.2)
  have h2 := mul_le_of_le_one_right (show 0 ≤ 1-(1-d)^2 by nlinarith [hd.1,hd.2]) hm
  unfold Block.deadline Block.tau
  apply le_min
  · apply le_trans (sub_le_sub (min_le_left _ _) le_rfl)
    linarith [hd.1]
  · apply le_trans (sub_le_sub (min_le_right _ _) le_rfl)
    linarith [sq_nonneg d]

lemma round_block {n : ℕ} {e : ℝ} (hu : u.feasible h) (hn : 0 < n)
    (he : 1 ≤ n*e) :
    ∃ v : Block, v.feasible (h-e) ∧ (∃ m : ℕ, m ≤ n ∧ (m:ℝ) = n*v.p) ∧
      u.deadline 1 - e ≤ v.deadline 1 := by
  obtain ⟨hp,ha,hb,hc,hd,hx,hy⟩ := hu
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let m := ⌊n*u.p⌋₊
  let p := (m:ℝ)/n
  have hm : (m:ℝ) ≤ n*u.p := Nat.floor_le (mul_nonneg hn'.le hp.1)
  have pl : p ≤ u.p := (div_le_iff₀ hn').mpr (by linarith)
  have pg : u.p - p ≤ e := by
    have hf : n*u.p < (m:ℝ)+1 := Nat.lt_floor_add_one _
    unfold p
    rw [sub_le_comm,le_div_iff₀ hn']
    linarith
  have mn : m ≤ n := by exact_mod_cast hm.trans (mul_le_of_le_one_right hn'.le hp.2)
  have non := sub_nonneg.mpr pl
  have eq (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) :
      p*x+(1-p)*y ≤ u.p*x+(1-u.p)*y+e := by
    linarith [mul_nonneg non hx,mul_le_of_le_one_right non hy]
  refine ⟨⟨p,u.a,u.b,u.c,u.d⟩,⟨⟨by unfold p; positivity,pl.trans hp.2⟩,ha,hb,hc,hd,?_,?_⟩,
    ⟨m,mn,(mul_div_cancel₀ _ hn'.ne').symm⟩,?_⟩
  · dsimp
    linarith [eq _ _ (cost_range ha).1 (cost_range hc).2]
  · dsimp
    linarith [eq _ _ (cost_range hb).1 (cost_range hd).2]
  · simp only [Block.deadline,Block.tau]
    apply le_min
    · apply le_trans (sub_le_sub (min_le_left _ _) le_rfl)
      linarith [mul_le_of_le_one_right non ha.2]
    · apply le_trans (sub_le_sub (min_le_right _ _) le_rfl)
      linarith [mul_le_of_le_one_right non (mul_le_one₀ ha.2 hb.1 hb.2),
        mul_nonneg non (mul_nonneg hc.1 hd.1)]

end Liminal
