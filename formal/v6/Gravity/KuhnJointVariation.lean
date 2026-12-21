import Gravity.KuhnJointChart
import Gravity.FiniteKuhnVariation

/-! Compose the genuinely shared BVP constructor and the sampled-action
theorem. No separate angular or area array is present in the input. -/
namespace SAQG.Sections.Gravity.IntrinsicKuhnAngle
open AffineStar FlatDevelopedJet GeodesicRescaled RegisteredHingeArea
open scoped ContDiff
noncomputable section

structure JointKuhnControl where
  chart : JointChart
  strain : ℝ → LinearStrain
  matched : matchedKuhnJets (jointAngleChart chart) strain
  energies : ContDiff ℝ 5 (fun p : ShapeControl => fun e : StarEdge => chart.normalizedEnergy (p,e))
  areaBranch : ∀ p, 0<gramDet (fun i => chart.normalizedEnergy (p,hingeSideEdge i))
  test : ShapeControl → ℝ
  testSmooth : ContDiff ℝ 3 test

def JointKuhnControl.template (Q : JointKuhnControl) : KuhnJetTemplate :=
  KuhnJetTemplate.ofJointChart Q.chart Q.strain Q.matched Q.energies Q.areaBranch Q.test Q.testSmooth

theorem calibrated_joint_kuhn_action {ι : Type} [Fintype ι] (G : ι → JointKuhnControl) (T : ℝ) :
    ∃ δ A B : ℝ, 0<δ ∧ 0≤A ∧ 0≤B ∧
      ∀ (R : SampledHistory (K:=ℝ)) (L : LocalChartEstimates R),
        0≤R.F →
        (∀ n t, (R.mesh n t).hinges=(R.mesh n 0).hinges) →
        (∀ n, |L.meshScale n|≤δ) →
        SampledKuhnRegistration (fun i => (G i).template) R L →
        (∀ n, ContDiff ℝ 3 (R.action n)) ∧
          ∀ n t, |t|≤T → |iteratedDeriv 3 (R.action n) t|≤
            8*((2*R.F*A)*B)*L.countConst :=
  calibrated_finite_kuhn_variation (fun i => (G i).template) T

end
end SAQG.Sections.Gravity.IntrinsicKuhnAngle
