import Dynamics.AxialFiniteWindow
import Dynamics.AxialFiveStrainBudget

/-! The §24 window is the measured energy squared Λ², not an
independent fitted cutoff in the relative velocity chart. -/
noncomputable section
open Set MeasureTheory
namespace SAQG.Full.Dynamics.AxialWindow
open PressureLineMoments

theorem literal_cutoff_axial_integrals (y L : ℝ) (hy : 0<y) (h : 4*y<L^2) :
    let v := speed y (L^2)
    (∫ s in Ioo (4*y) (L^2),scalarCut y s/(2*Real.pi*s^2))=(v-v^3/3)/(8*Real.pi) ∧
    (∫ s in Ioo (4*y) (L^2),majoranaCut y s/(2*Real.pi*s^2))=v^3/(24*Real.pi) := by
  intro v
  have hL : 0<L^2 := (by positivity : 0<4*y).trans h
  have h0 : 0<1-4*y/L^2 := sub_pos.mpr ((div_lt_one hL).2 h)
  have h1 : 1-4*y/L^2<1 := sub_lt_self _ (by positivity)
  have hv : v∈Ioo (0:ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr h0, by simpa [v,speed] using Real.sqrt_lt_sqrt h0.le h1⟩
  have hv2 : v^2=1-4*y/L^2 := Real.sq_sqrt h0.le
  have hcut : 4*y/(1-v^2)=L^2 := by
    rw [hv2,show 1-(1-4*y/L^2)=4*y/L^2 by ring]
    field_simp [hy.ne',hL.ne']
  have H := literal_finite_axial_window y v hy hv
  change
    (∫ s in Ioo (4*y) (4*y/(1-v^2)),scalarCut y s/(2*Real.pi*s^2))=(v-v^3/3)/(8*Real.pi) ∧
    (∫ s in Ioo (4*y) (4*y/(1-v^2)),majoranaCut y s/(2*Real.pi*s^2))=v^3/(24*Real.pi) at H
  rwa [hcut] at H

theorem literal_cutoff_paired_line_weight (y L : ℝ) (hy : 0<y) (h : 4*y<L^2) :
    (∫ s in Ioo (4*y) (L^2),scalarCut y s/(2*Real.pi*s^2))+
    (∫ s in Ioo (4*y) (L^2),majoranaCut y s/(2*Real.pi*s^2))=
      speed y (L^2)/(8*Real.pi) := by
  obtain ⟨hs,hm⟩ := literal_cutoff_axial_integrals y L hy h
  rw [hs,hm]
  ring

theorem literal_cutoff_weight_mono (a b L : ℝ) (ha : 0<a) (hab : a≤b) (h : 4*b<L^2) :
    (∫ s in Ioo (4*b) (L^2),scalarCut b s/(2*Real.pi*s^2))+
    (∫ s in Ioo (4*b) (L^2),majoranaCut b s/(2*Real.pi*s^2)) ≤
    (∫ s in Ioo (4*a) (L^2),scalarCut a s/(2*Real.pi*s^2))+
    (∫ s in Ioo (4*a) (L^2),majoranaCut a s/(2*Real.pi*s^2)) := by
  have hb := ha.trans_le hab
  have hbL : 0<L^2 := (by positivity : 0<4*b).trans h
  rw [literal_cutoff_paired_line_weight b L hb h,literal_cutoff_paired_line_weight a L ha (by linarith)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold speed
  exact Real.sqrt_le_sqrt (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) hbL.le) _)

#print axioms literal_cutoff_axial_integrals
#print axioms literal_cutoff_paired_line_weight
#print axioms literal_cutoff_weight_mono
end SAQG.Full.Dynamics.AxialWindow
