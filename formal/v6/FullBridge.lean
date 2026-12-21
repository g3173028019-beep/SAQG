import Quantum.RegisteredCalibration

/-!
Long manuscript's common coefficient, from one prepared body to its registered
mesh family and the *conditional* weak action limit. The matched lever is fixed
once, on the reference member. Nothing here constructs geodesic chart estimates.
-/
open Set SAQG.Full.Dynamics SAQG.Sections.Gravity

namespace SAQG.Comparison
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem prepared_pair_and_weak_action
    {G Guide Record : Type u} (P : SAQG.Quantum.PreparedMass ι G Guide Record)
    (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R)
    (M rho ell : ℝ) (hrho : rho ≠ 0) (hell : ell ≠ 0)
    (hF : 0 ≤ R.F)
    (hq : (R.mesh 0 0).charge (R.mesh 0 0).reference =
      rho*M*(ell*P.port.guideJ P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b))
    (hA : (R.mesh 0 0).registeredArea (R.mesh 0 0).reference = 2*Real.pi*rho*ell)
    (t : ℝ) :
    let x := P.preparation.loads.x
    let a := P.preparation.loads.a
    let b := P.preparation.loads.b
    let F := M*P.port.guideJ x a b/(4*Real.pi)
    HasDerivWithinAt (pairKernelZ P.port.dynamics M x a b) F (Ioi 0) 0 ∧
      SAQG.Gravity.converges (fun n => R.action n t) (F*L.smoothIntegral t) := by
  dsimp only
  let m := R.mesh 0 0
  classical
  obtain ⟨hread, hderiv⟩ := P.registered_calibration m M rho ell hrho hell hq hA m.reference
  have hFref : m.charge m.reference/(2*m.registeredArea m.reference) = R.F := by
    have hg := R.fixedGain 0 0
    change m.calibratedGain = 2*R.F at hg
    unfold Mesh.calibratedGain at hg
    field_simp [m.areaNe m.reference] at hg ⊢
    linarith
  rw [hFref] at hread hderiv
  constructor
  · rw [← hread]; exact hderiv
  · rw [← hread]; exact weak_calibrated_action R L hF t
#print axioms prepared_pair_and_weak_action
end SAQG.Comparison
