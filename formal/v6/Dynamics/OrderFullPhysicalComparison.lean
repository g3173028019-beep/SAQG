import Dynamics.OrderExposure
import Dynamics.OrderRigidBridge
import Dynamics.OrderZeroChain

/-! One physical §20 experiment, one common guide work, and the four
original responses on the *same* rectangular load exposure. -/
noncomputable section
open MeasureTheory Filter Set SAQG.Quantum
open SAQG.Full.Dynamics.ComplianceCone
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_all_four_same_calibration_spacelike_order (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0<x) (ha : 0<a) (hb : 0<b)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hs : baseVisibleSpread S) :
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    HasDerivWithinAt (pairKernelZ S.dynamics M x a b) F (Ioi 0) 0 ∧
    pairCM M*(∫ q, actualPoleRadial S (x+q.1+q.2) 0 ∂exposureMeasure a b)=F ∧
    pairCM M*(∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) 0 ∂exposureMeasure a b)=F ∧
    ∃! r : ℝ, x+guideF S.dynamics 0<r ∧ pairCM M*rectangleCompliance a b r=F ∧
      ∀ z>0,
        let p := poleExposureKernel S M x a b z
        let q := pairKernelZ S.dynamics M x a b z
        let n := complianceExposureKernel S M x a b z
        let R := bareMatchedRigidResponse M a b r z
        0<p ∧ p<q ∧ q<n ∧ n<R ∧ R⁻¹<n⁻¹ ∧ n⁻¹<q⁻¹ ∧ q⁻¹<p⁻¹ := by
  intro F
  have hD := spectral_dynamics_inherits_actual_gap S hg
  have hF : pairCM M*(∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) 0
      ∂exposureMeasure a b)=F := literalCompliance_common_F S.dynamics M δ x a b hd hD hx.le ha.le hb.le
  have hP : (∫ q, actualPoleRadial S (x+q.1+q.2) 0 ∂exposureMeasure a b) =
      ∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) 0 ∂exposureMeasure a b := by
    apply integral_congr_ae
    filter_upwards [exposure_support_inner a b] with q hq
    apply physical_pole_nu_zero_equal
    linarith [hq.1.1,hq.2.1]
  refine ⟨pair_calibration S.dynamics M x a b δ hx.le ha.le hb.le hd hD,by rw [hP,hF],hF,?_⟩
  obtain ⟨r,⟨hr,hCal,hRight⟩,hUnique⟩ :=
    literal_compliance_vs_unique_physical_rigid S M x a b δ hM hx ha hb hd hg hs
  have hMπ : 0<pairCM M := by unfold pairCM; positivity
  have hScale : pairCM M*(8*Real.pi*guideWorkJ S.dynamics x a b)=F := by
    unfold pairCM F
    field_simp [Real.pi_ne_zero] <;> ring
  refine ⟨r,⟨hr,by rw [hCal,hScale],?_⟩,?_⟩
  · intro z hz
    dsimp only
    obtain ⟨hFirst,hMiddle⟩ := actual_exposure_order_on_physical_gap S hs M x a b δ z hM hx.le ha hb hd hz hg
    have hLast : complianceExposureKernel S M x a b z < bareMatchedRigidResponse M a b r z :=
      hRight z hz
    have hp := actual_exposure_pole_pos S hs M x a b δ z hM hx.le ha hb hd hz hg
    have hq := hp.trans hFirst
    have hn := hq.trans hMiddle
    have hR := hn.trans hLast
    exact ⟨hp,hFirst,hMiddle,hLast,
      (inv_lt_inv₀ hR hn).2 hLast,(inv_lt_inv₀ hn hq).2 hMiddle,(inv_lt_inv₀ hq hp).2 hFirst⟩
  · intro t ht
    refine hUnique t ⟨ht.1,?_⟩
    refine ⟨mul_left_cancel₀ hMπ.ne' (ht.2.1.trans hScale.symm),?_⟩
    intro z hz
    exact (ht.2.2 z hz).2.2.2.1

#print axioms actual_all_four_same_calibration_spacelike_order
end SAQG.Full.Dynamics
