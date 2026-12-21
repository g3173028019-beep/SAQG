import PartitionBridge
import Gravity.ContinuumReal
import Dynamics.MixedPairMeasure

/-! A single measured mass preparation fixes the positive finite-transfer
response, its long-guide derivative at zero, and the shared coefficient in the
conditional weak action limit. No joint choice of eigenbasis over load is
assumed; the positivity statement is about the actual mixed response measure. -/
open Set Filter Topology SAQG.Full.Dynamics SAQG.Sections.Gravity

namespace SAQG.Comparison
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem joint_response_and_weak_action
    {G Guide Record : Type u} (P : SAQG.Quantum.PreparedMass ι G Guide Record)
    (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R)
    (M rho ell : ℝ) (hrho : rho ≠ 0) (hell : ell ≠ 0) (hF : 0 ≤ R.F)
    (hq : (R.mesh 0 0).charge (R.mesh 0 0).reference =
      rho*M*(ell*P.port.guideJ P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b))
    (hA : (R.mesh 0 0).registeredArea (R.mesh 0 0).reference = 2*Real.pi*rho*ell) :
    let x := P.preparation.loads.x
    let a := P.preparation.loads.a
    let b := P.preparation.loads.b
    let F := M*P.port.guideJ x a b/(4*Real.pi)
    ∃ μ : PositiveShearMeasure,
      (∀ z ≥ 0, pairKernelZ P.port.dynamics M x a b z =
        z*(M/(32*Real.pi^2))*μ.response z) ∧
      HasDerivWithinAt (pairKernelZ P.port.dynamics M x a b) F (Ioi 0) 0 ∧
      ∀ t, SAQG.Gravity.converges (fun n => R.action n t) (F*L.smoothIntegral t) := by
  dsimp only
  obtain ⟨δ, hd, hg⟩ := P.port.has_positive_gap
  have hx : 0 ≤ P.preparation.loads.x := by rw [P.hx]; exact mul_self_nonneg _
  refine ⟨mixedExposureShearMeasure P.port P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b δ hx hd hg, ?_, ?_, ?_⟩
  · intro z hz
    exact pairKernel_single_shear_measure P.port M _ _ _ δ z hx hd hg hz
  · exact (prepared_pair_and_weak_action P R L M rho ell hrho hell hF hq hA 0).1
  · intro t
    exact (prepared_pair_and_weak_action P R L M rho ell hrho hell hF hq hA t).2
/-- The two weak variations have the *same* coefficient read in the
finite-transfer experiment. The uniform third-derivative estimates, including
those of the geometric mesh family, remain genuine separate hypotheses. -/
theorem joint_response_and_variations
    {G Guide Record : Type u} (P : SAQG.Quantum.PreparedMass ι G Guide Record)
    (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R)
    (M rho ell r C : ℝ) (hrho : rho ≠ 0) (hell : ell ≠ 0)
    (hF : 0 ≤ R.F) (hr : 0 < r) (hC : 0 ≤ C)
    (hq : (R.mesh 0 0).charge (R.mesh 0 0).reference =
      rho*M*(ell*P.port.guideJ P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b))
    (hA : (R.mesh 0 0).registeredArea (R.mesh 0 0).reference = 2*Real.pi*rho*ell)
    (meshSmooth : ∀ n, ContDiff ℝ 3 (R.action n))
    (bulkSmooth : ContDiff ℝ 3 (fun t => R.F*L.smoothIntegral t))
    (meshBound : ∀ n t, |t|≤r → |iteratedDeriv 3 (R.action n) t|≤C)
    (bulkBound : ∀ t, |t|≤r → |iteratedDeriv 3 (fun t => R.F*L.smoothIntegral t) t|≤C) :
    let x := P.preparation.loads.x
    let a := P.preparation.loads.a
    let b := P.preparation.loads.b
    let F := M*P.port.guideJ x a b/(4*Real.pi)
    ∃ μ : PositiveShearMeasure,
      (∀ z ≥ 0, pairKernelZ P.port.dynamics M x a b z =
        z*(M/(32*Real.pi^2))*μ.response z) ∧
      HasDerivWithinAt (pairKernelZ P.port.dynamics M x a b) F (Ioi 0) 0 ∧
      Tendsto (fun n => iteratedDeriv 1 (R.action n) 0) atTop
        (𝓝 (iteratedDeriv 1 (fun t => F*L.smoothIntegral t) 0)) ∧
      Tendsto (fun n => iteratedDeriv 2 (R.action n) 0) atTop
        (𝓝 (iteratedDeriv 2 (fun t => F*L.smoothIntegral t) 0)) := by
  dsimp only
  obtain ⟨μ, hμ, hslope, _⟩ := joint_response_and_weak_action P R L M rho ell hrho hell hF hq hA
  refine ⟨μ, hμ, hslope, ?_⟩
  let m := R.mesh 0 0
  classical
  obtain ⟨hread, _⟩ := P.registered_calibration m M rho ell hrho hell hq hA m.reference
  have hFref : m.charge m.reference/(2*m.registeredArea m.reference) = R.F := by
    have hg := R.fixedGain 0 0
    change m.calibratedGain = 2*R.F at hg
    unfold Mesh.calibratedGain at hg
    field_simp [m.areaNe m.reference] at hg ⊢
    linarith
  rw [← hread, hFref]
  exact ⟨real_first_variation_chain R L hF r C hr hC meshSmooth bulkSmooth meshBound bulkBound,
    real_hessian_chain R L hF r C hr hC meshSmooth bulkSmooth meshBound bulkBound⟩

#print axioms joint_response_and_variations
#print axioms joint_response_and_weak_action
end SAQG.Comparison
