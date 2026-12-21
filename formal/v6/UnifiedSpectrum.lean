import UnifiedResponse
import Dynamics.MixedPairResidue

/-! The analytically continued response and its massless residue come from the
same measured spectral port as the weak gravity coefficient. In particular the
continuation is not fitted to a separately prescribed Newton constant. -/
open Set Filter Topology MeasureTheory SAQG.Full.Dynamics SAQG.Sections.Gravity

namespace SAQG.Comparison

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem prepared_complex_and_geometric_comparison
    {G Guide Record : Type u} (P : SAQG.Quantum.PreparedMass ι G Guide Record)
    (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R)
    (M rho ell δ : ℝ) (hM : 0 < M) (hrho : rho ≠ 0) (hell : ell ≠ 0)
    (ha : 0 < P.preparation.loads.a) (hb : 0 < P.preparation.loads.b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ P.port.mass i ^ 2)
    (hF : 0 ≤ R.F)
    (hq : (R.mesh 0 0).charge (R.mesh 0 0).reference =
      rho*M*(ell*P.port.guideJ P.preparation.loads.x P.preparation.loads.a P.preparation.loads.b))
    (hA : (R.mesh 0 0).registeredArea (R.mesh 0 0).reference = 2*Real.pi*rho*ell) :
    let x := P.preparation.loads.x
    let a := P.preparation.loads.a
    let b := P.preparation.loads.b
    let F := M*P.port.guideJ x a b/(4*Real.pi)
    ∃ μ : PositiveShearMeasure,
      μ.mu ≪ (volume : Measure ℝ) ∧
      (∀ (z : ℝ), 0 ≤ z → pairResponseComplex μ M (z:ℂ) =
        (pairKernelZ P.port.dynamics M x a b z : ℂ)) ∧
      AnalyticOn ℂ (pairResponseComplex μ M) (pairComplexDomain μ) ∧
      HasDerivWithinAt (pairKernelZ P.port.dynamics M x a b) F (Ioi 0) 0 ∧
      Tendsto (fun z : ℂ => z*(pairResponseComplex μ M z)⁻¹)
        (𝓝[≠] (0:ℂ)) (𝓝 ((F:ℂ)⁻¹)) ∧
      (∀ t, SAQG.Gravity.converges (fun n => R.action n t) (F*L.smoothIntegral t)) := by
  dsimp only
  let x := P.preparation.loads.x
  let a := P.preparation.loads.a
  let b := P.preparation.loads.b
  have hx : 0 ≤ x := by dsimp [x]; rw [P.hx]; exact mul_self_nonneg _
  refine ⟨mixedExposureShearMeasure P.port x a b δ hx hd hg,
    mixedExposure_ac P.port x a b δ hx hd hg,
    fun z hz => mixedPairComplex_euclidean P.port M x a b δ z hx hd hg hz,
    pairResponseComplex_analytic _ M, ?_, ?_, ?_⟩
  · exact (prepared_pair_and_weak_action P R L M rho ell hrho hell hF hq hA 0).1
  · rw [← P.port.dynamics_work x a b]
    exact mixed_pair_inverse_massless_residue_positive P.port M x a b δ hM hx ha hb hd hg
  · intro t
    exact (prepared_pair_and_weak_action P R L M rho ell hrho hell hF hq hA t).2

#print axioms prepared_complex_and_geometric_comparison

end SAQG.Comparison
