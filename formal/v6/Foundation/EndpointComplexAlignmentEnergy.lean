import Foundation.EndpointDiskAlignment
import Mathlib.Analysis.Complex.RealDeriv

/-! §4.04: arbitrary complex endpoint preparation on the actual center disk,
and the printed physical cost for the actual relative and center
derivatives, with no radial symmetry constraint. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
namespace SAQG.Foundation.EndpointComplexAlignmentEnergy
open Set MeasureTheory
open EndpointDiskAlignment EndpointBesselFirstRoot
noncomputable section

def endpointAxis (axis : Bool) : ℝ×ℝ := if axis then (1,0) else (0,1)

def diskComplexKinetic (f : ℝ×ℝ→ℂ) (p : ℝ×ℝ) : ℝ :=
  ‖fderiv ℝ f p (endpointAxis true)‖^2+‖fderiv ℝ f p (endpointAxis false)‖^2

def centerMomentum (ℏ : ℝ) (f : ℝ×ℝ→ℂ) (axis : Bool) (p : ℝ×ℝ) : ℂ :=
  -Complex.I*(ℏ:ℂ)*fderiv ℝ f p (endpointAxis axis)

def relativeAlignmentCoordinate (θ : ℝ) (f : ℝ×ℝ→ℂ) (axis : Bool) (p : ℝ×ℝ) : ℂ :=
  (if axis then -Complex.I else Complex.I)*(θ:ℂ)*fderiv ℝ f p (endpointAxis axis)

def alignmentCostDensity (lamY θ : ℝ) (f : ℝ×ℝ→ℂ) (p : ℝ×ℝ) : ℝ :=
  lamY/2*(‖relativeAlignmentCoordinate θ f true p‖^2+
    ‖relativeAlignmentCoordinate θ f false p‖^2)

theorem complex_kinetic_continuous (f : ℝ×ℝ→ℂ) (F : ContDiff ℝ 1 f) :
    Continuous (diskComplexKinetic f) := by
  have C (a : ℝ×ℝ) : Continuous (fun p : ℝ×ℝ => fderiv ℝ f p a) := by
    have C0 : Continuous (fderiv ℝ f) := F.continuous_fderiv (by decide)
    have C1 : Continuous ((ContinuousLinearMap.apply ℝ ℂ a) ∘ fderiv ℝ f) :=
      (ContinuousLinearMap.apply ℝ ℂ a).continuous.comp C0
    exact C1
  exact ((C (endpointAxis true)).norm.pow 2).add ((C (endpointAxis false)).norm.pow 2)

theorem actual_complex_rayleigh_on_disk (R b j : ℝ) (hR : 0<R) (hb : 0≤b) (hbR : b<R)
    (hj : 0<j) (Hj : ∀ x : ℝ, 0<x → x<j → 0<Jzero x)
    (f : ℝ×ℝ→ℂ) (F : ContDiff ℝ 1 f)
    (zeroBeyond : ∀ p : ℝ×ℝ,b^2≤p.1^2+p.2^2 → f p=0) :
    (j/R)^2*(∫ p in actualDisk R,‖f p‖^2) ≤ ∫ p in actualDisk R,diskComplexKinetic f p := by
  let u := fun p => (f p).re
  let v := fun p => (f p).im
  have hu : ContDiff ℝ 1 u := Complex.reCLM.contDiff.comp F
  have hv : ContDiff ℝ 1 v := Complex.imCLM.contDiff.comp F
  have du (p a : ℝ×ℝ) : fderiv ℝ u p a=(fderiv ℝ f p a).re :=
    congrArg (fun L : (ℝ×ℝ)→L[ℝ]ℝ=>L a) (Complex.reCLM.hasFDerivAt.comp p
      (F.differentiable (by norm_num) p).hasFDerivAt).fderiv
  have dv (p a : ℝ×ℝ) : fderiv ℝ v p a=(fderiv ℝ f p a).im :=
    congrArg (fun L : (ℝ×ℝ)→L[ℝ]ℝ=>L a) (Complex.imCLM.hasFDerivAt.comp p
      (F.differentiable (by norm_num) p).hasFDerivAt).fderiv
  have Su := actual_real_disk_rayleigh R b j hR hb hbR hj Hj u hu
    (fun p h=>by simp [u,zeroBeyond p h])
  have Sv := actual_real_disk_rayleigh R b j hR hb hbR hj Hj v hv
    (fun p h=>by simp [v,zeroBeyond p h])
  have M : (fun p=>‖f p‖^2) = fun p=>(u p)^2+(v p)^2 := by
    funext p
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [u,v,pow_two]
  have K : diskComplexKinetic f=fun p=>cartesianKinetic u p+cartesianKinetic v p := by
    funext p
    unfold diskComplexKinetic cartesianKinetic endpointAxis
    simp only [Bool.false_eq_true,ite_true,ite_false,du,dv,←Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  have C := actualDisk_compact hR.le
  have IU : IntegrableOn (fun p=>(u p)^2) (actualDisk R) :=
    (hu.continuous.pow 2).continuousOn.integrableOn_compact C
  have IV : IntegrableOn (fun p=>(v p)^2) (actualDisk R) :=
    (hv.continuous.pow 2).continuousOn.integrableOn_compact C
  have KU : IntegrableOn (cartesianKinetic u) (actualDisk R) :=
    (cartesianKinetic_continuous u hu).continuousOn.integrableOn_compact C
  have KV : IntegrableOn (cartesianKinetic v) (actualDisk R) :=
    (cartesianKinetic_continuous v hv).continuousOn.integrableOn_compact C
  rw [M,K,integral_add IU IV,integral_add KU KV]
  linarith

theorem actual_alignment_density_cartesian (lamY θ : ℝ) (f : ℝ×ℝ→ℂ) (p : ℝ×ℝ) :
    alignmentCostDensity lamY θ f p=(lamY*θ^2/2)*diskComplexKinetic f p := by
  unfold alignmentCostDensity relativeAlignmentCoordinate diskComplexKinetic
  simp only [ite_true,ite_false,Bool.false_eq_true,norm_mul,norm_neg,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem actual_alignment_density_center_momentum (lamY θ ℏ : ℝ) (hℏ : ℏ ≠ 0)
    (f : ℝ×ℝ→ℂ) (p : ℝ×ℝ) :
    alignmentCostDensity lamY θ f p=(lamY*θ^2/(2*ℏ^2))*
      (‖centerMomentum ℏ f true p‖^2+‖centerMomentum ℏ f false p‖^2) := by
  rw [actual_alignment_density_cartesian]
  unfold centerMomentum diskComplexKinetic
  simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp [hℏ]

theorem original_alignment_actual_disk_cost (lamY θ R b : ℝ) (hlamY : 0≤lamY)
    (hR : 0<R) (hb : 0≤b) (hBR : b<R) (f : ℝ×ℝ→ℂ) (F : ContDiff ℝ 1 f)
    (zeroBeyond : ∀ p : ℝ×ℝ,b^2≤p.1^2+p.2^2 → f p=0)
    (normalized : (∫ p in actualDisk R,‖f p‖^2)=1) :
    ∃ j : ℝ, 0<j ∧ Complex.besselJ 0 (j:ℂ)=0 ∧ (∀ x : ℝ, 0<x → x<j → 0<Jzero x) ∧
      lamY*θ^2*j^2/(2*R^2)≤∫ p in actualDisk R,alignmentCostDensity lamY θ f p := by
  obtain ⟨j,hj,hJ,HJ⟩ := actual_BesselJ0_first_positive_zero
  refine ⟨j,hj,hJ,HJ,?_⟩
  have K := actual_complex_rayleigh_on_disk R b j hR hb hBR hj HJ f F zeroBeyond
  rw [normalized,mul_one] at K
  simp_rw [actual_alignment_density_cartesian]
  rw [integral_const_mul]
  have L := mul_le_mul_of_nonneg_left K (show 0≤lamY*θ^2/2 by positivity)
  convert L using 1
  field_simp [hR.ne']

#print axioms actual_complex_rayleigh_on_disk
#print axioms actual_alignment_density_center_momentum
#print axioms original_alignment_actual_disk_cost
end
end SAQG.Foundation.EndpointComplexAlignmentEnergy
