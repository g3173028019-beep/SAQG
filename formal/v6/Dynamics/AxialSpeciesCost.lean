import Dynamics.AxialPhysicalWindow

/-! Source §24 real-species counting on the same literal finite window. -/
noncomputable section
open Set MeasureTheory
namespace SAQG.Full.Dynamics.AxialWindow
open PressureLineMoments

def scalarWindow (y L : ℝ) :=
  ∫ s in Ioo (4*y) (L^2),scalarCut y s/(2*Real.pi*s^2)
def majWindow (y L : ℝ) :=
  ∫ s in Ioo (4*y) (L^2),majoranaCut y s/(2*Real.pi*s^2)

private theorem physical_speed_mono (a b L : ℝ) (ha : 0<a) (hab : a≤b) (h : 4*b<L^2) :
    0≤speed b (L^2) ∧ speed b (L^2)≤speed a (L^2) ∧ speed a (L^2)≤1 := by
  have hb := ha.trans_le hab
  have hL : 0<L^2 := (by positivity : 0<4*b).trans h
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) hL.le) _),?_⟩
  have H := Real.sqrt_le_sqrt (show 1-4*a/L^2≤1 by
    exact sub_le_self _ (by positivity))
  simpa [speed] using H

private theorem scalarHub_mono {u v : ℝ} (h0 : 0≤u) (hUV : u≤v) (hV : v≤1) :
    u-u^3/3 ≤ v-v^3/3 := by
  have hv : 0≤v := h0.trans hUV
  have hu2 := pow_le_pow_left₀ h0 (hUV.trans hV) 2
  have hv2 := pow_le_pow_left₀ hv hV 2
  have huv := mul_le_mul (hUV.trans hV) hV hv zero_le_one
  have h : 0≤(v-u)*(1-(u^2+u*v+v^2)/3) :=
    mul_nonneg (sub_nonneg.mpr hUV) (by linarith [hu2,hv2,huv])
  nlinarith only [h]

theorem actual_scalar_window_mono (a b L : ℝ) (ha : 0<a) (hab : a≤b) (h : 4*b<L^2) :
    scalarWindow b L ≤ scalarWindow a L := by
  have hb := ha.trans_le hab
  have hA : 4*a<L^2 := by linarith
  have hh := physical_speed_mono a b L ha hab h
  unfold scalarWindow
  rw [(literal_cutoff_axial_integrals b L hb h).1,
    (literal_cutoff_axial_integrals a L ha hA).1]
  exact div_le_div_of_nonneg_right (scalarHub_mono hh.1 hh.2.1 hh.2.2) (by positivity)

theorem actual_majorana_window_mono (a b L : ℝ) (ha : 0<a) (hab : a≤b) (h : 4*b<L^2) :
    majWindow b L ≤ majWindow a L := by
  have hb := ha.trans_le hab
  have hA : 4*a<L^2 := by linarith
  have hh := physical_speed_mono a b L ha hab h
  unfold majWindow
  rw [(literal_cutoff_axial_integrals b L hb h).2,
    (literal_cutoff_axial_integrals a L ha hA).2]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hh.1 hh.2.1 _) (by positivity)

theorem actual_triplet_axial_cost (y L : ℝ) (hy : 0<y) (h : 4*y<L^2) :
    (∑ _ : Fin 6, (scalarWindow y L+majWindow y L)) = 3*speed y (L^2)/(4*Real.pi) := by
  unfold scalarWindow majWindow
  simp [literal_cutoff_paired_line_weight y L hy h]
  ring

theorem actual_four_species_axial_cost (a b c d m L : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (ha' : a≤m) (hb' : b≤m) (hc' : c≤m) (hd' : d≤m) (h : 4*m<L^2) :
    2*speed m (L^2)/(8*Real.pi) ≤
      scalarWindow a L+scalarWindow b L+majWindow c L+majWindow d L := by
  have hE : scalarWindow m L+majWindow m L=speed m (L^2)/(8*Real.pi) :=
    literal_cutoff_paired_line_weight m L (ha.trans_le ha') h
  rw [show 2*speed m (L^2)/(8*Real.pi)=2*(speed m (L^2)/(8*Real.pi)) by ring, ← hE]
  linarith [actual_scalar_window_mono a m L ha ha' h,
    actual_scalar_window_mono b m L hb hb' h,
    actual_majorana_window_mono c m L hc hc' h,
    actual_majorana_window_mono d m L hd hd' h]

#print axioms actual_scalar_window_mono
#print axioms actual_majorana_window_mono
#print axioms actual_triplet_axial_cost
#print axioms actual_four_species_axial_cost
end SAQG.Full.Dynamics.AxialWindow
