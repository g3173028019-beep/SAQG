import Dynamics.FractionsAxialSpectrum
import Dynamics.FractionsContinuousEdge
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Exact rectangular-sampling reduction to the triangular threshold
cap, for positive s and before either finite exposure upper face cuts
that cap. It supplies the actual continuous reference kernel used in
the coefficient calculation. -/
namespace SAQG.Full.Dynamics.Fractions
open Set MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 1250000

private theorem inverse_sqrt_eq_rpow_neg (z : ℝ) (hz : 0≤z) :
    (Real.sqrt z)⁻¹=z^(-1/2:ℝ) := by
  rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)=-(1/2) by norm_num,Real.rpow_neg hz]

theorem cutoff_inverse_sqrt_bin (ε b : ℝ) (hb : 0≤b) (hCap : ε≤4*b) :
    (∫ v in (0:ℝ)..b,(Real.sqrt (ε-4*v))⁻¹)=Real.sqrt ε/2 := by
  by_cases hε : ε≤0
  · have hz : (∫ v in (0:ℝ)..b,(Real.sqrt (ε-4*v))⁻¹)=∫ _ : ℝ in (0:ℝ)..b,(0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb
      intro t ht
      change (Real.sqrt (ε-4*t))⁻¹=0
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith only [hε,ht.1]),inv_zero]
    rw [hz,intervalIntegral.integral_zero,Real.sqrt_eq_zero_of_nonpos hε,zero_div]
  · have hp : 0<ε := lt_of_not_ge hε
    have hn : ε-4*b≤0 := sub_nonpos.mpr hCap
    have eh : EqOn (fun z : ℝ => z^(-1/2:ℝ)) (fun z => (Real.sqrt z)⁻¹) (uIoo (0:ℝ) ε) := by
      intro z hz
      rw [uIoo_of_le hp.le] at hz
      exact (inverse_sqrt_eq_rpow_neg z hz.1.le).symm
    have hR : IntervalIntegrable (fun z : ℝ => z^(-1/2:ℝ)) volume 0 ε :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hR' := hR.congr_uIoo eh
    have hL : EqOn (fun _ : ℝ => (0:ℝ)) (fun z => (Real.sqrt z)⁻¹) (uIoo (ε-4*b) 0) := by
      intro z hz
      rw [uIoo_of_le hn] at hz
      change 0=(Real.sqrt z)⁻¹
      rw [Real.sqrt_eq_zero_of_nonpos hz.2.le,inv_zero]
    have hV : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume (ε-4*b) 0 :=
      continuous_const.intervalIntegrable _ _
    have hL' := hV.congr_uIoo hL
    have hi : (∫ z in (0:ℝ)..ε,(Real.sqrt z)⁻¹)=2*Real.sqrt ε := by
      rw [intervalIntegral.integral_congr_uIoo eh.symm,integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -1/2)),
        show (-1/2:ℝ)+1=1/2 by norm_num,Real.zero_rpow (by norm_num : (1/2:ℝ)≠0),
        sub_zero,←Real.sqrt_eq_rpow]
      ring
    have hl : (∫ z in (ε-4*b)..0,(Real.sqrt z)⁻¹)=0 := by
      rw [intervalIntegral.integral_congr_uIoo hL.symm,intervalIntegral.integral_zero]
    have hSub := intervalIntegral.integral_comp_sub_mul (a:=0) (b:=b) (f:=fun z : ℝ => (Real.sqrt z)⁻¹)
      (show (4:ℝ)≠0 by norm_num) ε
    rw [mul_zero,sub_zero,smul_eq_mul,
      ←intervalIntegral.integral_add_adjacent_intervals hL' hR',hl,hi,zero_add] at hSub
    rw [hSub]
    ring

theorem exact_continuous_rigid_axial_rectangle (s y x a b : ℝ)
    (hs : 0<s) (ha : 0≤a) (hb : 0≤b)
    (hA : s-4*(y+x)≤4*a) (hB : s-4*(y+x)≤4*b) :
    (∫ u in (0:ℝ)..a,∫ v in (0:ℝ)..b,rigidAxialLine (y+x+u+v) s)=
      Real.sqrt s*(max 0 (s-4*(y+x)))^(3/2:ℝ)/12 := by
  let ε := s-4*(y+x)
  have he (u v : ℝ) : rigidAxialLine (y+x+u+v) s=
      Real.sqrt s*(Real.sqrt (ε-4*u-4*v))⁻¹ := by
    let z := y+x+u+v
    have H : 1-4*z/s=(ε-4*u-4*v)/s := by
      dsimp only [z,ε]
      field_simp [hs.ne']
      ring
    by_cases hh : 4*z<s
    · change (if 4*z<s then (Real.sqrt (1-4*z/s))⁻¹ else 0)=_
      rw [ite_eq_left hh,H,Real.sqrt_div' _ hs.le,inv_div,div_eq_mul_inv]
    · change (if 4*z<s then (Real.sqrt (1-4*z/s))⁻¹ else 0)=_
      have hh' : ε-4*u-4*v≤0 := by dsimp only [z,ε] at hh ⊢; linarith
      rw [ite_eq_right hh,Real.sqrt_eq_zero_of_nonpos hh',inv_zero,mul_zero]
  have hInner (u : ℝ) (hu : u∈Ioo (0:ℝ) a) :
      (∫ v in (0:ℝ)..b,rigidAxialLine (y+x+u+v) s)=
        Real.sqrt s*(Real.sqrt (ε-4*u)/2) := by
    simp_rw [he,intervalIntegral.integral_const_mul]
    rw [cutoff_inverse_sqrt_bin (ε-4*u) b hb (by dsimp only [ε]; linarith only [hB,hu.1])]
  rw [intervalIntegral.integral_congr_Ioo_of_le ha hInner,intervalIntegral.integral_const_mul]
  have h : (∫ u in (0:ℝ)..a,Real.sqrt (ε-4*u)/2)=(max 0 ε)^(3/2:ℝ)/12 := by
    by_cases hp : 0<ε
    · have hεa : ε/4≤a := by dsimp only [ε] at hp ⊢; linarith
      have hBdy : Continuous (fun u : ℝ => ε-4*u) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have hC : Continuous (fun u : ℝ => Real.sqrt (ε-4*u)/2) :=
        (Real.continuous_sqrt.comp hBdy).div_const 2
      rw [←intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable 0 (ε/4))
        (hC.intervalIntegrable (ε/4) a),continuous_edge_triangle_factor ε hp]
      have hZero : (∫ u in (ε/4)..a,Real.sqrt (ε-4*u)/2)=0 := by
        calc
          _=(∫ _ : ℝ in (ε/4)..a,(0:ℝ)) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hεa
            intro u hu
            change Real.sqrt (ε-4*u)/2=0
            rw [Real.sqrt_eq_zero_of_nonpos (by linarith only [hu.1]),zero_div]
          _=0 := intervalIntegral.integral_zero
      rw [hZero,add_zero,max_eq_right hp.le]
    · have hε : ε≤0 := le_of_not_gt hp
      have hZero : (∫ u in (0:ℝ)..a,Real.sqrt (ε-4*u)/2)=0 := by
        calc
          _=(∫ _ : ℝ in (0:ℝ)..a,(0:ℝ)) := by
            apply intervalIntegral.integral_congr_Ioo_of_le ha
            intro u hu
            change Real.sqrt (ε-4*u)/2=0
            rw [Real.sqrt_eq_zero_of_nonpos (by linarith only [hε,hu.1]),zero_div]
          _=0 := intervalIntegral.integral_zero
      rw [hZero,max_eq_left hε,Real.zero_rpow (by norm_num : (3/2:ℝ)≠0),zero_div]
  rw [h]
  ring

#print axioms cutoff_inverse_sqrt_bin
#print axioms exact_continuous_rigid_axial_rectangle
end
end SAQG.Full.Dynamics.Fractions
