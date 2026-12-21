import Release.CentreGeneratorCfc
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The derivatives of the exact bounded functional-calculus regulators.
The unbounded generator limit on the physical domain is separate. -/
namespace SAQG.Release.CentreUnitaryCutoff
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cutoffEvolution_eq_exp (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (p ε t : ℝ) (hε : 0<ε) :
    cutoffEvolution R p ε t =
      NormedSpace.exp (t • ((-Complex.I) • regularFrequencyOp R p ε)) := by
  let f : ℂ→ℂ := fun w => (centreFrequency p ε w.re : ℂ)
  let c : ℂ := (t:ℂ)*(-Complex.I)
  let g : ℂ→ℂ := fun w => c*f w
  have hf : Continuous f := Complex.continuous_ofReal.comp
    ((centreFrequency_scalar_continuous p ε hε).comp Complex.continuous_re)
  have hg : Continuous g := continuous_const.mul hf
  have hn : IsStarNormal (cfc g R) := cfc_predicate g R
  have hω : cfc g R = c • regularFrequencyOp R p ε := by
    exact cfc_const_mul c f R hf.continuousOn
  calc
    cutoffEvolution R p ε t = cfc (fun w => Complex.exp (g w)) R := by
      refine cfc_congr (fun w _ => ?_)
      unfold film cutoffPhase g c f
      congr 1
      ring
    _ = cfc Complex.exp (cfc g R) :=
      cfc_comp' Complex.exp g R Complex.continuous_exp.continuousOn
        hg.continuousOn hR.isStarNormal
    _ = NormedSpace.exp (cfc g R) := CFC.complex_exp_eq_normedSpace_exp hn
    _ = _ := by
      rw [hω]
      congr 1
      dsimp only [c]
      rw [mul_smul]
      rfl

theorem cutoffEvolution_hasDerivAt (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (p ε t : ℝ) (hε : 0<ε) :
    HasDerivAt (cutoffEvolution R p ε)
      (cutoffEvolution R p ε t*((-Complex.I) • regularFrequencyOp R p ε)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂:=ℝ) ((-Complex.I) • regularFrequencyOp R p ε) t
  simpa only [←cutoffEvolution_eq_exp R hR p ε _ hε] using h

#print axioms cutoffEvolution_eq_exp
#print axioms cutoffEvolution_hasDerivAt
end
end SAQG.Release.CentreUnitaryCutoff
