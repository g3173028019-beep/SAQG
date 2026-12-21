import Gravity.Section27CornerMetric
import Gravity.Section27WeldRadius
import Gravity.Section27CoreScale

/-! The actual cap tensor in genuine Cartesian coordinates, including
its smooth, exactly flat extension across the vertex. Away from the
centre this is the original dρ²+S²dφ², not a prescribed smooth extension. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace SAQG.Full.Gravity.ProductScreen

def flatDot (v w : ℝ×ℝ) : ℝ := v.1*w.1+v.2*w.2

def concreteCapMetric (z v w : ℝ×ℝ) : ℝ :=
  if cornerNormSq z=0 then flatDot v w
  else radialForm z v*radialForm z w+
    (coreRadius actualSmoothUnitCore.w (1/2) (cornerRad z))^2 *
      (angularForm z v*angularForm z w)

theorem actual_cartesian_polar_metric_identity (z v w : ℝ×ℝ) (h : 0<cornerNormSq z) :
    radialForm z v*radialForm z w+
      (cornerRad z)^2*(angularForm z v*angularForm z w)=flatDot v w := by
  have hr : (cornerRad z)^2=cornerNormSq z := Real.sq_sqrt h.le
  have hr' : cornerRad z*cornerRad z=cornerNormSq z := by simpa only [pow_two] using hr
  simp only [radialForm,angularForm,div_mul_div_comm,hr,hr']
  field_simp [h.ne']
  simp [cornerNormSq,flatDot] <;> ring

theorem actual_concrete_cap_centre_flat (z v w : ℝ×ℝ) (h : cornerRad z≤1) :
    concreteCapMetric z v w=flatDot v w := by
  by_cases hz : cornerNormSq z=0
  · simp [concreteCapMetric,hz]
  · rw [concreteCapMetric,if_neg hz]
    have hpos : 0<cornerNormSq z := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hz)
    have hh : cornerRad z≤actualSmoothUnitCore.a := h
    have hR := core_exact_centre actualSmoothUnitCore (1/2) (cornerRad z) (Real.sqrt_nonneg _) hh
    rw [hR]
    exact actual_cartesian_polar_metric_identity z v w hpos

abbrev CapMetricInput := (ℝ×ℝ)×((ℝ×ℝ)×(ℝ×ℝ))

theorem actual_concrete_cap_cartesian_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : CapMetricInput=>concreteCapMetric q.1 q.2.1 q.2.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hN : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : CapMetricInput=>cornerNormSq q.1) := by
    unfold cornerNormSq
    fun_prop
  have hRadCont : Continuous (fun q : CapMetricInput=>cornerRad q.1) :=
    Real.continuous_sqrt.comp hN.continuous
  by_cases h : cornerNormSq p.1=0
  · have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : CapMetricInput=>flatDot q.2.1 q.2.2) := by
      unfold flatDot
      fun_prop
    apply hD.contDiffAt.congr_of_eventuallyEq
    have hp : cornerRad p.1<1 := by rw [cornerRad,h,Real.sqrt_zero]; norm_num
    filter_upwards [(isOpen_lt hRadCont continuous_const).mem_nhds hp] with q hq
    exact actual_concrete_cap_centre_flat q.1 q.2.1 q.2.2 (show cornerRad q.1<1 from hq).le
  · have hpos : 0<cornerNormSq p.1 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h)
    have hR : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : CapMetricInput=>cornerRad q.1) p := hN.contDiffAt.sqrt h
    have hRne : cornerRad p.1≠0 := (Real.sqrt_pos.mpr hpos).ne'
    have hS := (smooth_material_gives_smooth_core_radius actualSmoothUnitCore.w (1/2)
      actualSmoothUnitCore_smooth).contDiffAt.comp p hR
    have radialL : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : CapMetricInput=>radialForm q.1 q.2.1) p := by
      have hdot : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : CapMetricInput=>q.1.1*q.2.1.1+q.1.2*q.2.1.2) := by fun_prop
      exact hdot.contDiffAt.div hR hRne
    have radialR : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : CapMetricInput=>radialForm q.1 q.2.2) p := by
      have hdot : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : CapMetricInput=>q.1.1*q.2.2.1+q.1.2*q.2.2.2) := by fun_prop
      exact hdot.contDiffAt.div hR hRne
    have angleL : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : CapMetricInput=>angularForm q.1 q.2.1) p := by
      have hcross : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : CapMetricInput=>q.1.1*q.2.1.2-q.1.2*q.2.1.1) := by fun_prop
      exact hcross.contDiffAt.div hN.contDiffAt h
    have angleR : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun q : CapMetricInput=>angularForm q.1 q.2.2) p := by
      have hcross : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : CapMetricInput=>q.1.1*q.2.2.2-q.1.2*q.2.2.1) := by fun_prop
      exact hcross.contDiffAt.div hN.contDiffAt h
    have hC := (radialL.mul radialR).add ((hS.pow 2).mul (angleL.mul angleR))
    apply hC.congr_of_eventuallyEq
    have hm : p∈{q : CapMetricInput | (0:ℝ)<cornerNormSq q.1} := hpos
    filter_upwards [(isOpen_lt continuous_const hN.continuous).mem_nhds hm] with q hq
    simp [concreteCapMetric,(show 0<cornerNormSq q.1 from hq).ne']

theorem actual_concrete_cap_metric_positive (z v : ℝ×ℝ) (hv : v≠0) :
    0<concreteCapMetric z v v := by
  have hq : 0<flatDot v v := by
    have hxy : v.1≠0 ∨ v.2≠0 := by
      by_contra h
      push_neg at h
      exact hv (Prod.ext h.1 h.2)
    rcases hxy with e|e
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr e) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr e)
  by_cases hz : cornerNormSq z=0
  · simpa only [concreteCapMetric,hz,if_pos] using hq
  · have hz' : 0<cornerNormSq z :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hz)
    have hS := core_positive_radius actualSmoothUnitCore (1/2) (cornerRad z)
      (by norm_num) (by norm_num) (Real.sqrt_pos.mpr hz')
    rw [concreteCapMetric,if_neg hz]
    have hP := actual_cartesian_polar_metric_identity z v v hz'
    by_cases hr : radialForm z v=0
    · rw [hr,zero_mul,zero_add] at hP ⊢
      have ha : angularForm z v≠0 := by
        intro he
        rw [he,mul_zero,mul_zero] at hP
        exact hq.ne' hP.symm
      exact mul_pos (sq_pos_of_pos hS) (mul_self_pos.mpr ha)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr)
        (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

#print axioms actual_cartesian_polar_metric_identity
#print axioms actual_concrete_cap_centre_flat
#print axioms actual_concrete_cap_cartesian_smooth
#print axioms actual_concrete_cap_metric_positive
end SAQG.Full.Gravity.ProductScreen
