import Liminal.Reduction
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology

noncomputable section
open Set Real
namespace Liminal
variable {ι : Type*} [Fintype ι]

/-- If every probability distribution on the columns admits a good response,
one row in a compact convex payoff set works simultaneously on all columns. -/
theorem simultaneous {S : Set (ι → ℝ)} {B : ℝ} (hc : Convex ℝ S) (hk : IsCompact S)
    (hne : S.Nonempty)
    (h : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → mass p = 1 → ∃ r ∈ S, avg p r ≤ B) :
    ∃ r ∈ S, ∀ i, r i ≤ B := by
  classical
  let b : ι → ℝ := fun _ => B
  by_contra no
  have disj : Disjoint (Iic b) S := Set.disjoint_left.mpr (fun v hv hv' => no ⟨v,hv',hv⟩)
  obtain ⟨f,u,v,hl,hu,hr⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic b) isClosed_Iic hc hk disj
  let e : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  let w : ι → ℝ := fun i => f (e i)
  have repr (r : ι → ℝ) : f r = avg w r := by
    have eq : (∑ i, r i • e i) = r := by
      ext j
      simp [Finset.sum_apply, e]
    conv => lhs; rw [← eq]
    simp [avg,w, map_sum, mul_comm]
  have ub := hl b (show b ∈ Iic b from Set.mem_Iic.mpr le_rfl)
  have hw (i : ι) : 0 ≤ w i := by
    by_contra! hneg
    let t := (u - f b) / (-w i)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ub.le) (by linarith)
    have ht' : t * (-w i) = u - f b := div_mul_cancel₀ _ (by linarith)
    have hb : b - t • e i ∈ Iic b := by
      intro j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact sub_le_self _ (mul_nonneg ht (by unfold e; split <;> norm_num))
    have bad := hl _ hb
    rw [map_sub, map_smul, smul_eq_mul] at bad
    change f b - t * w i < u at bad
    linarith
  have hm : 0 < mass w := by
    have hnn : 0 ≤ mass w := Finset.sum_nonneg fun i _ => hw i
    rcases hnn.eq_or_lt with hz|hp
    · have z (i : ι) : w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := w) (fun j _ => hw j)).mp hz.symm i (Finset.mem_univ _)
      obtain ⟨a,ha⟩ := hne
      have lt := (ub.trans hu).trans (hr _ ha)
      rw [repr,repr] at lt
      simp [avg,z] at lt
    · exact hp
  obtain ⟨a,ha,havg⟩ := h (fun i => (mass w)⁻¹ * w i)
    (fun i => mul_nonneg (inv_nonneg.mpr hm.le) (hw i))
    (by change ∑ i, (mass w)⁻¹ * w i = 1; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hm.ne')
  have lt := (ub.trans hu).trans (hr _ ha)
  rw [repr,repr] at lt
  have hb : avg w b = mass w * B := by simp only [avg, b, mass, Finset.sum_mul]
  rw [hb] at lt
  unfold avg at havg
  simp only [mul_assoc, ← Finset.mul_sum] at havg
  exact (not_le.mpr lt) ((inv_mul_le_iff₀ hm).mp havg)

end Liminal
