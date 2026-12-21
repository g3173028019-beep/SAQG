import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Original §18 regulated sideband recoil at the same measured coefficients.
The input entries are the actual excitation gap, energy of the mounting
quanta, and squared matrix element. This file proves the exact inertial
inequalities for the finite spectrum after identifying those entries. -/
noncomputable section
namespace SAQG.Full.Dynamics.DressedSidebands
variable {ι : Type*} [Fintype ι]

def staticCost (d e w : ι→ℝ) : ℝ :=
  2*∑ i, w i*e i/(d i*(d i+e i))

def liveResponse (d e w : ι→ℝ) (z : ℝ) : ℝ :=
  staticCost d e w + 2*(∑ i, (w i/(d i+e i))*(z/((d i+e i)^2+z)))

def frozenInertia (d w : ι→ℝ) : ℝ :=
  2*∑ i, w i/(d i)^3

def liveInertia (d e w : ι→ℝ) : ℝ :=
  2*∑ i, w i/(d i+e i)^3

theorem exact_static_recoil (d e w : ι→ℝ) (hd : ∀ i, 0<d i) (he : ∀ i, 0≤e i) :
    2*(∑ i, w i/d i)-2*(∑ i, w i/(d i+e i)) = staticCost d e w := by
  unfold staticCost
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(hd i).ne',(add_pos_of_pos_of_nonneg (hd i) (he i)).ne']
  ring

theorem staticCost_nonnegative (d e w : ι→ℝ) (hd : ∀ i, 0<d i) (he : ∀ i, 0≤e i)
    (hw : ∀ i, 0≤w i) : 0≤staticCost d e w := by
  unfold staticCost
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (mul_nonneg (hw i) (he i)) (mul_nonneg (hd i).le (add_nonneg (hd i).le (he i)))

theorem staticCost_positive_of_visible (d e w : ι→ℝ) (hd : ∀ i, 0<d i) (he : ∀ i, 0≤e i)
    (hw : ∀ i, 0≤w i) (hvis : ∃ i, 0<w i ∧ 0<e i) : 0<staticCost d e w := by
  unfold staticCost
  apply mul_pos (by norm_num)
  obtain ⟨i,hi,hi'⟩ := hvis
  refine Finset.sum_pos' (fun j _ => div_nonneg (mul_nonneg (hw j) (he j))
    (mul_nonneg (hd j).le (add_nonneg (hd j).le (he j)))) ?_
  exact ⟨i,Finset.mem_univ _,div_pos (mul_pos hi hi')
    (mul_pos (hd i) (add_pos_of_pos_of_nonneg (hd i) (he i)))⟩

private theorem inverse_deficit (d e : ℝ) (hd : 0<d) (he : 0≤e) :
    d⁻¹-(d+e)⁻¹=e/(d*(d+e)) := by
  field_simp [hd.ne',(add_pos_of_pos_of_nonneg hd he).ne']
  ring

private theorem cubic_deficit (d e m : ℝ) (hm : 0<m) (hd : m≤d) (he : 0≤e) :
    0≤(d^3)⁻¹-((d+e)^3)⁻¹ ∧
    (d^3)⁻¹-((d+e)^3)⁻¹ ≤ (3/(m^2))*(e/(d*(d+e))) := by
  have hd' : 0<d := hm.trans_le hd
  have hde : 0<d+e := add_pos_of_pos_of_nonneg hd' he
  have xy : (d+e)⁻¹≤d⁻¹ := inv_anti₀ hd' (le_add_of_nonneg_right he)
  have xm : d⁻¹≤m⁻¹ := inv_anti₀ hm hd
  have y0 : 0≤(d+e)⁻¹ := (inv_pos.mpr hde).le
  have x0 : 0≤d⁻¹ := y0.trans xy
  have hx : (d⁻¹)^2≤(m⁻¹)^2 := pow_le_pow_left₀ x0 xm _
  have h1 := pow_le_pow_left₀ y0 xy 3
  have hxy := mul_le_mul_of_nonneg_left xy x0
  have hyx := pow_le_pow_left₀ y0 xy 2
  have hle : (d⁻¹)^2+d⁻¹*(d+e)⁻¹+((d+e)⁻¹)^2≤3/(m^2) := by
    rw [div_eq_mul_inv,← inv_pow]
    nlinarith
  simp only [← inv_pow]
  refine ⟨sub_nonneg.mpr h1,?_⟩
  calc
    _ = (d⁻¹-(d+e)⁻¹)*((d⁻¹)^2+d⁻¹*(d+e)⁻¹+((d+e)⁻¹)^2) := by ring
    _ ≤ (d⁻¹-(d+e)⁻¹)*(3/(m^2)) := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr xy)
    _ = _ := by rw [inverse_deficit d e hd' he]; ring

theorem original_frozen_inertia_deficit (d e w : ι→ℝ) (m : ℝ) (hm : 0<m)
    (hd : ∀ i, m≤d i) (he : ∀ i, 0≤e i) (hw : ∀ i, 0≤w i) :
    0≤frozenInertia d w-liveInertia d e w ∧
    frozenInertia d w-liveInertia d e w ≤ 3*staticCost d e w/m^2 := by
  have heq : frozenInertia d w-liveInertia d e w =
      2*∑ i, w i*((d i^3)⁻¹-((d i+e i)^3)⁻¹) := by
    unfold frozenInertia liveInertia
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  constructor
  · apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (cubic_deficit _ _ _ hm (hd i) (he i)).1)
  · calc
      _ ≤ 2*∑ i, (3/(m^2))*(w i*e i/(d i*(d i+e i))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_left (cubic_deficit _ _ _ hm (hd i) (he i)).2 (hw i)
        convert h using 1 <;> ring
      _ = _ := by
        unfold staticCost
        rw [← Finset.mul_sum]
        ring

theorem liveResponse_has_actual_slope (d e w : ι→ℝ) (hd : ∀ i, 0<d i) (he : ∀ i, 0≤e i) :
    HasDerivAt (liveResponse d e w) (liveInertia d e w) 0 := by
  have hdr (i : ι) : (d i+e i)^2 ≠ 0 :=
    pow_ne_zero _ (add_pos_of_pos_of_nonneg (hd i) (he i)).ne'
  have h (i : ι) :
      HasDerivAt (fun z : ℝ => (w i/(d i+e i))*(z/((d i+e i)^2+z)))
        (w i/(d i+e i)^3) 0 := by
    have H := ((hasDerivAt_id (0:ℝ)).div ((hasDerivAt_id (0:ℝ)).const_add ((d i+e i)^2))
      (by simpa only [id_eq,add_zero] using hdr i)).const_mul (w i/(d i+e i))
    convert H using 1
    · rfl
    · simp only [id_eq,add_zero,mul_zero,zero_sub,sub_zero,one_mul,mul_one]
      have hn := (add_pos_of_pos_of_nonneg (hd i) (he i)).ne'
      field_simp [hn]
  have H := (HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => h i).const_mul (2:ℝ)
  change HasDerivAt
    (fun z : ℝ => staticCost d e w+2*(∑ i, (w i/(d i+e i))*(z/((d i+e i)^2+z))))
    (2*∑ i, w i/(d i+e i)^3) 0
  exact H.const_add (staticCost d e w)

#print axioms exact_static_recoil
#print axioms staticCost_nonnegative
#print axioms staticCost_positive_of_visible
#print axioms original_frozen_inertia_deficit
#print axioms liveResponse_has_actual_slope
end SAQG.Full.Dynamics.DressedSidebands
