import Gravity.Section27CapInverse

/-! The actual source inverse tensor controls the Euclidean coordinate
norm uniformly, including the origin. -/
namespace SAQG.Full.Gravity.ProductScreen.LocalPoincare
open Set MeasureTheory intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem actual_cap_inverse_dominates_cartesian (z p : ℝ×ℝ) :
    p.1^2+p.2^2≤actualCapInverseEnergy z p := by
  rw [actual_cap_inverse_energy_rotated]
  have hdet := actual_cap_area_det_positive z
  apply (le_div_iff₀ hdet).mpr
  by_cases hz : cornerNormSq z=0
  · simp [concreteCapAreaDet,concreteCapMetric,hz,quarterTurn,flatDot,capE₀,capE₁]
    nlinarith
  have hz' : 0<cornerNormSq z :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hz)
  let r := cornerRad z
  let S := coreRadius actualSmoothUnitCore.w (1/2) r
  have hr : 0<r := Real.sqrt_pos.mpr hz'
  have hr2 : r^2=cornerNormSq z := Real.sq_sqrt hz'.le
  have hS0 : 0≤S := (core_positive_radius actualSmoothUnitCore (1/2) r
    (by norm_num) (by norm_num) hr).le
  have hSr : S≤r := by
    have hh : 0≤∫ v in (0:ℝ)..r,(r-v)*actualSmoothUnitCore.w v :=
      intervalIntegral.integral_nonneg hr.le
        (fun v hv=>mul_nonneg (sub_nonneg.mpr hv.2) (actualSmoothUnitCore.nonneg v))
    unfold S coreRadius
    linarith only [hh]
  let A := radialForm z p
  let B := angularForm z p
  have hNorm : p.1^2+p.2^2=A^2+r^2*B^2 := by
    have he := actual_cartesian_polar_metric_identity z p p hz'
    change A*A+r^2*(B*B)=p.1*p.1+p.2*p.2 at he
    calc
      p.1^2+p.2^2=p.1*p.1+p.2*p.2 := by ring
      _ = A*A+r^2*(B*B) := he.symm
      _ = _ := by ring
  have hR : radialForm z (quarterTurn p)=-(r*B) := by
    unfold quarterTurn radialForm B angularForm
    rw [←hr2]
    change (z.1*(-p.2)+z.2*p.1)/r=-(r*((z.1*p.2-z.2*p.1)/r^2))
    field_simp [hr.ne']
    ring
  have hB : angularForm z (quarterTurn p)=A/r := by
    unfold quarterTurn angularForm A radialForm
    rw [←hr2]
    change (z.1*p.1-z.2*(-p.2))/r^2=((z.1*p.1+z.2*p.2)/r)/r
    field_simp [hr.ne']
    ring
  rw [actual_cartesian_cap_det_away z hz', hNorm, concreteCapMetric,ite_eq_right hz,hR,hB]
  change (A^2+r^2*B^2)*(S/r)^2≤(-(r*B))*(-(r*B))+S^2*(A/r*(A/r))
  have hSq := pow_le_pow_left₀ hS0 hSr 2
  have hA : (A^2+r^2*B^2)*(S/r)^2=(A^2)*(S/r)^2+S^2*B^2 := by
    field_simp [hr.ne']
  have hZ : -(r*B)* -(r*B)+S^2*(A/r*(A/r))=r^2*B^2+(A^2)*(S/r)^2 := by ring
  rw [hA,hZ]
  linarith only [mul_le_mul_of_nonneg_right hSq (sq_nonneg B)]

theorem actual_cap_density_weighted_inverse_ellipticity (z p : ℝ×ℝ) :
    (1/2:ℝ)*(p.1^2+p.2^2)≤concreteCapAreaWeight z*actualCapInverseEnergy z p := by
  have h := actual_cap_inverse_dominates_cartesian z p
  have hw := (actual_cartesian_cap_area_weight_bounds z).1
  exact mul_le_mul hw h (add_nonneg (sq_nonneg _) (sq_nonneg _))
    ((show (0:ℝ)≤1/2 by norm_num).trans hw)

theorem actual_cap_inverse_energy_continuous :
    Continuous (fun y : (ℝ×ℝ)×(ℝ×ℝ)=>actualCapInverseEnergy y.1 y.2) := by
  have hGa : Continuous (fun q : CapMetricInput => concreteCapMetric q.1 q.2.1 q.2.2) :=
    actual_concrete_cap_cartesian_smooth.continuous
  have hG (v w : ℝ×ℝ) : Continuous (fun z=>concreteCapMetric z v w) := by
    have hArg : Continuous (fun z : ℝ×ℝ => (z,(v,w))) := continuous_id.prodMk continuous_const
    exact hGa.comp hArg
  have hd : Continuous concreteCapAreaDet :=
    ((hG capE₀ capE₀).mul (hG capE₁ capE₁)).sub ((hG capE₀ capE₁).pow 2)
  have hQ : Continuous (fun y : (ℝ×ℝ)×(ℝ×ℝ)=>
      concreteCapMetric y.1 (quarterTurn y.2) (quarterTurn y.2)) := by
    have hr : Continuous quarterTurn := continuous_snd.neg.prodMk continuous_fst
    have hArg : Continuous (fun y : (ℝ×ℝ)×(ℝ×ℝ)=>(y.1,(quarterTurn y.2,quarterTurn y.2))) :=
      continuous_fst.prodMk ((hr.comp continuous_snd).prodMk (hr.comp continuous_snd))
    exact hGa.comp hArg
  have hEq : (fun y : (ℝ×ℝ)×(ℝ×ℝ)=>actualCapInverseEnergy y.1 y.2)=
      (fun y => concreteCapMetric y.1 (quarterTurn y.2) (quarterTurn y.2)/concreteCapAreaDet y.1) :=
    funext (fun y=>actual_cap_inverse_energy_rotated y.1 y.2)
  rw [hEq]
  exact hQ.div (hd.comp continuous_fst) (fun y=>(actual_cap_area_det_positive y.1).ne')

#print axioms actual_cap_inverse_dominates_cartesian
#print axioms actual_cap_density_weighted_inverse_ellipticity
#print axioms actual_cap_inverse_energy_continuous
end
end SAQG.Full.Gravity.ProductScreen.LocalPoincare
