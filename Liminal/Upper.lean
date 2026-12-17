import Liminal.Sample

/-! From a legal opening to a guaranteed deadline in the discrete game. -/
noncomputable section
open Real Finset
namespace Liminal.Game
variable {n k m N : ℕ}

def D (c : Fin n → ℝ) (x : Cube n) := dist (uniform (Fin n)) c (bit x)

def releaseTime (c : Fin n → ℝ) (Y : Finset (Cube n)) :=
  (1+avg (uniform (Fin n)) (fun i => |c i| * |mean Y i|))/2

private theorem release_nonneg (c : Fin n → ℝ) (Y : Finset (Cube n)) :
    0 ≤ releaseTime c Y := by
  unfold releaseTime avg
  exact div_nonneg (add_nonneg zero_le_one (sum_nonneg fun i _ =>
    mul_nonneg (uniform_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))) (by norm_num)

private theorem some_close (c : Fin n → ℝ) {Y : Finset (Cube n)} (hY : Y.Nonempty) :
    ∃ x ∈ Y, D c x ≤ releaseTime c Y := by
  letI : Nonempty Y := hY.to_subtype
  by_contra! bad
  have hu := uniform_mass Y
  have ht := avg_strict (p := uniform Y) (c := releaseTime c Y)
    (f := fun x => dist (uniform (Fin n)) c (bit x.val))
    uniform_nonneg hu (fun x => bad _ x.property)
  rw [dist_mean _ _ _ hu (fun x => bit x.val)] at ht
  change releaseTime c Y < dist (uniform (Fin n)) c (mean Y) at ht
  have he : -avg (uniform (Fin n)) (fun i => c i * mean Y i) ≤
      avg (uniform (Fin n)) (fun i => |c i| * |mean Y i|) := by
    unfold avg
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_neg]
    simp only [← abs_mul]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (uniform_nonneg _)
  unfold releaseTime dist at ht
  linarith

/-- Maximize over actual menus. This avoids choosing a continuous maximizer. -/
theorem opening {O : Finset (Cube n)} (hn : 0 < n) (hk : 0 < k) (hO : O.card = k) :
    ∃ τ : ℝ, 0 ≤ τ ∧ (∀ U : Finset (Cube n), k ≤ U.card → ∃ x ∈ U, D (mean O) x ≤ τ) ∧
    ∃ c : Fin n → ℝ, (∀ i, |c i| ≤ 1) ∧ ∀ x : Cube n,
      F (rate n k) < D (mean O) x → D c x + τ ≤ F (rate n k) := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  let sets := univ.filter (fun U : Finset (Cube n) => U.card = k)
  obtain ⟨Y,hy,hmax⟩ := exists_max_image sets (releaseTime (mean O))
    ⟨O,mem_filter.mpr ⟨mem_univ _,hO⟩⟩
  have hyk := (mem_filter.mp hy).2
  have hY := card_pos.mp (hyk.symm ▸ hk : 0 < Y.card)
  have ho := card_pos.mp (hO.symm ▸ hk : 0 < O.card)
  refine ⟨_,release_nonneg (mean O) Y,?_,?_⟩
  · intro U hu
    obtain ⟨Z,hz,he⟩ := exists_subset_card_eq hu
    obtain ⟨x,hx,hd⟩ := some_close (mean O) (Y := Z) (card_pos.mp (by omega))
    exact ⟨x,hz hx,hd.trans (hmax Z (mem_filter.mpr ⟨mem_univ _,he⟩))⟩
  · let S := univ.filter (fun x => F (rate n k) < D (mean O) x)
    have ex := menu_budget hn ho
    have ey := menu_budget hn hY
    rw [hO] at ex
    rw [hyk] at ey
    obtain ⟨c,hc,hcov⟩ := cover (uniform (Fin n)) (mean O) (fun i => |mean Y i|)
      (fun x : S => bit x.val) uniform_nonneg (uniform_mass _) (mean_bound ho)
      (fun i => ⟨abs_nonneg _,mean_bound hY i⟩) ex ey
      (fun x i => (bit_abs _ _).le) (fun x => (mem_filter.mp x.property).2)
    exact ⟨c,hc,fun x hx => hcov ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩⟩

/-- Uniform finite upper bound, with an arbitrary positive list length m.
No entropy or geometric certificates are assumed. -/
theorem cube_upper (hn : 0 < n) (hk : 0 < k) (hk' : k ≤ 2^n) (hm : 0 < m)
    (hN : 0 < N)
    (bound : n * F (rate n k) + 2*m + 2*(n/√m) + 1 ≤ (N:ℝ)) : finishes n k N := by
  apply cube_finish hk hN
  intro O legalO
  have hf : fresh (V := Cube n) hamming ∅ ∅ 0 = univ := by
    ext; simp [fresh,reached]
  have hO := legalO.2
  rw [hf,card_univ,show Fintype.card (Cube n) = 2^n by simp [Cube],min_eq_left hk'] at hO
  have ho : O.Nonempty := card_pos.mp (by omega)
  obtain ⟨τ,hτ,near,c,hc,far⟩ := opening hn hk hO
  obtain ⟨a,ha,early⟩ := sample hn hm (mean_bound ho) (menu_oracle ho)
  obtain ⟨b,_,late⟩ := sample hn hm hc (cube_oracle hc)
  let r := m + ⌈n*τ + n/√m⌉₊
  have rm : m ≤ r := Nat.le_add_right _ _
  have rn : (m:ℝ) + (n*τ + n/√m) ≤ r := by
    unfold r
    rw [Nat.cast_add]
    linarith [Nat.le_ceil ((n:ℝ)*τ + n/√m)]
  have rp : (r:ℝ) < m + (n*τ + n/√m) + 1 := by
    unfold r
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*τ + n/√m by positivity)]
  let play := fun i => if i < r then a i else b (i-r)
  refine ⟨⟨r,play,fun i hi => by simp [play,hi,ha],?_,?_⟩⟩
  · intro U hu
    obtain ⟨x,hx,hd⟩ := near U hu
    obtain ⟨i,hi,hix⟩ := early x
    refine ⟨x,hx,i,hi.trans_le rm,?_⟩
    simp only [play,if_pos (hi.trans_le rm)]
    unfold D at hd
    have hi' : (i:ℝ) < m := by exact_mod_cast hi
    have hh : (i:ℝ) + hamming (a i) x ≤ r := by
      linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact_mod_cast hh
  · intro x
    by_cases close : D (mean O) x ≤ F (rate n k)
    · obtain ⟨i,hi,hix⟩ := early x
      have hi' : (i:ℝ) < m := by exact_mod_cast hi
      unfold D at close
      have hh : (i:ℝ) + hamming (a i) x < N := by
        linarith [mul_le_mul_of_nonneg_left close (Nat.cast_nonneg n : (0:ℝ) ≤ n),
          show (0:ℝ) ≤ n/√m by positivity, Nat.cast_nonneg (α := ℝ) m]
      have hj : i + hamming (a i) x < N := by exact_mod_cast hh
      exact ⟨i,by omega,by simpa [play,hi.trans_le rm] using hj⟩
    · obtain ⟨j,hj,hjx⟩ := late x
      have hd := far x (lt_of_not_ge close)
      unfold D at hd
      have hj' : (j:ℝ) < m := by exact_mod_cast hj
      have hh : (r:ℝ) + j + hamming (b j) x < N := by
        linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have hi : r + j + hamming (b j) x < N := by exact_mod_cast hh
      exact ⟨r+j,by omega,by simpa [play,Nat.not_lt.mpr (Nat.le_add_right r j)] using hi⟩

end Liminal.Game
