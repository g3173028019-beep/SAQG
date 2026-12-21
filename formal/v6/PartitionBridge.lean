import FullBridge
import Gravity.PartitionJump

/-! The same prepared mass controls the continuum candidate when linearized
hinges are assembled via genuine Bochner collars and closed chart gauges.
Nonlinear uniform estimates and the linear bulk limit remain independent. -/
open Set SAQG.Full.Dynamics SAQG.Sections.Gravity
namespace SAQG.Comparison
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem prepared_pair_and_partitioned_action
    {G Guide Record : Type u} (P : SAQG.Quantum.PreparedMass ι G Guide Record)
    (R : SampledHistory (K:=ℝ))
    {U T X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (Q : RegisteredPartition U T X Y R)
    (pos : 0<Q.chartRadius) (scale : Nat → ℝ)
    (Mc C : ℝ) (hMc : 0≤Mc) (hC : 0≤C) (target : ℝ → ℝ)
    (remCount : ∀ n t, SAQG.Gravity.tot (R.mesh n t).hinges (fun _ => (1:ℝ))*(scale n)^4≤Mc)
    (nonlinear : ∀ t r, 0<r → r≤Q.chartRadius → ∃ M : Nat, ∀ n, M≤n →
      ∀ h ∈ (R.mesh n t).hinges,
        SAQG.Gravity.close (C*((scale n)^4)*(r*r))
          (2*(R.test n t h*((R.mesh n t).registeredArea h*(R.wedges n t).defect h)))
          (Q.linearizedTerm n t r h))
    (continuum : ∀ t r, 0<r → r≤Q.chartRadius →
        SAQG.Gravity.close ((Mc*C)*(r*r)) (target t) (Q.limit t r))
    (M rho ell : ℝ) (hrho : rho ≠ 0) (hell : ell ≠ 0) (hF : 0 ≤ R.F)
    (hq : (R.mesh 0 0).charge (R.mesh 0 0).reference =
      rho*M*(ell*P.port.guideJ P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b))
    (hA : (R.mesh 0 0).registeredArea (R.mesh 0 0).reference = 2*Real.pi*rho*ell)
    (t : ℝ) :
    let x := P.preparation.loads.x
    let a := P.preparation.loads.a
    let b := P.preparation.loads.b
    let F := M*P.port.guideJ x a b/(4*Real.pi)
    HasDerivWithinAt (pairKernelZ P.port.dynamics M x a b) F (Ioi 0) 0 ∧
      SAQG.Gravity.converges (fun n => R.action n t) (F*target t) := by
  exact prepared_pair_and_weak_action P R
    (Q.toLocalChartEstimates pos scale Mc C hMc hC target remCount nonlinear continuum)
    M rho ell hrho hell hF hq hA t
#print axioms prepared_pair_and_partitioned_action
end SAQG.Comparison
