import Liminal.Lower

/-! Realizing a two-block schedule by biased independent coordinates. -/
noncomputable section
open Real Finset
namespace Liminal.Game
variable {n : ℕ}

def pair (P : Finset (Fin n)) (a b : ℝ) (i : Fin n) := if i ∈ P then a else b

lemma sum_pair {P : Finset (Fin n)} {p : ℝ} (hp : (P.card:ℝ) = n*p) (a b : ℝ) :
    ∑ i, pair P a b i = n * (p*a + (1-p)*b) := by
  have hh (i : Fin n) : pair P a b i = (if i ∈ P then a-b else 0) + b := by
    unfold pair; split <;> ring
  simp only [hh,sum_add_distrib,sum_ite_mem,univ_inter,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,hp]
  ring

lemma gap_pair {P : Finset (Fin n)} {p : ℝ} (hp : (P.card:ℝ) = n*p) (a b c d : ℝ) :
    gap (pair P a b) (pair P c d) = n * ((1-(p*a*c+(1-p)*b*d))/2) := by
  have eq (i : Fin n) : pair P a b i * pair P c d i = pair P (a*c) (b*d) i := by
    simp only [pair]; split <;> rfl
  simp only [gap,eq,sum_pair hp]
  ring

lemma late_pair {P : Finset (Fin n)} {p : ℝ} (hp : (P.card:ℝ) = n*p) (x : Cube n) :
    n*((1-p)/2) ≤ gap (pair P (-1) 0) (bit x) := by
  have h : ∑ i, pair P (-1) 0 i * bit x i ≤ ∑ i, pair P 1 0 i := by
    apply sum_le_sum
    intro i _
    simp only [pair]
    split
    · linarith [(abs_le.mp (bit_abs x i).le).1]
    · simp
  rw [sum_pair hp] at h
  unfold gap
  linarith

def profile (P : Finset (Fin n)) (u : Block) (q s : ℝ) :=
  pair P (path q s u.a u.b) (path q s u.c u.d)

lemma entropy_pair {P : Finset (Fin n)} {u : Block} (hp : (P.card:ℝ) = n*u.p) (q s : ℝ) :
    entropy (profile P u q s) = n*log 2*(1-u.budget q s) := by
  let B := fun a : ℝ => binEntropy ((1+a)/2)
  have eq (i : Fin n) : binEntropy ((1+profile P u q s i)/2) =
      pair P (B (path q s u.a u.b)) (B (path q s u.c u.d)) i := by
    simp only [profile,pair]; split <;> rfl
  simp only [entropy,eq,sum_pair hp,B,Block.budget,cost]
  have hl : 0 < log 2 := log_pos (by norm_num)
  field_simp
  ring

lemma path_bound {x y s q : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hs : s ∈ Set.Icc 0 1) (hq : 0 ≤ q) : |path q s x y| ≤ q := by
  apply abs_le.mpr
  exact ⟨le_mix hs (by linarith [mul_nonneg hq hx.1])
    (by linarith [mul_le_of_le_one_right hq hy.2]),
    mix_le hs (mul_le_of_le_one_right hq hx.2) (by linarith [mul_nonneg hq hy.1])⟩

lemma profile_bound {u : Block} {h s q : ℝ} (hu : u.feasible h)
    (hs : s ∈ Set.Icc 0 1) (hq : 0 ≤ q) (P : Finset (Fin n)) (i : Fin n) :
    |profile P u q s i| ≤ q := by
  obtain ⟨_,ha,hb,hc,hd,_⟩ := hu
  unfold profile pair
  split
  · exact path_bound ha hb hs hq
  · exact path_bound hc hd hs hq

lemma slope_bound {x q : ℝ} (hx : |x| ≤ q) (hq : q < 1) :
    |slope x| ≤ -log ((1-q)/2) := by
  have hc (b : Bool) : (1-q)/2 ≤ coin x b ∧ coin x b ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    cases b <;> simp only [coin,sgn,if_true,Bool.false_eq_true,if_false] <;>
      constructor <;> linarith
  have hp : 0 < (1-q)/2 := by linarith
  have hb (b : Bool) := log_le_log hp (hc b).1
  have hn (b : Bool) := log_nonpos (hp.le.trans (hc b).1) (hc b).2
  unfold slope
  apply abs_le.mpr
  constructor <;> linarith [hb true,hb false,hn true,hn false]

end Liminal.Game
