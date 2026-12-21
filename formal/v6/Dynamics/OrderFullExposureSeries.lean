import Dynamics.OrderExposureMeasuredMoments
import Dynamics.OrderZeroChain

/-! Long manuscript 45f0de4, §20, eqs:chain: every true coefficient
of the same **full** load rectangle at the same measured F, and the
unique calibrated physical rigid gap. The finite measured Gaussian
sector has a positive expansion radius; no statement here includes
independent quantum contact operators or the massless graviton cut. -/
noncomputable section
open MeasureTheory Filter Set SAQG.Quantum
open SAQG.Full.Dynamics.ComplianceCone
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def measuredPoleCoefficient (S : SpectralPort ι) (M x a b : ℝ) (n : ℕ) : ℝ :=
  pairCM M * actualPoleExposureCoefficient S x a b n

def measuredPairCoefficient (S : SpectralPort ι) (M x a b : ℝ) (n : ℕ) : ℝ :=
  pairCM M * actualPairExposureCoefficient S x a b n

def measuredNuCoefficient (S : SpectralPort ι) (M x a b d : ℝ)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (n : ℕ) : ℝ :=
  pairCM M * actualNuCDFExposureCoefficient S d hd hg x a b n

def matchedRigidCoefficient (M a b r : ℝ) (n : ℕ) : ℝ :=
  pairCM M * actualRigidExposureCoefficient a b r n

private theorem coefficient_at_zero {A : ℕ→ℝ} {f : ℝ}
    (H : HasSum (fun n => (-(0:ℝ))^n*A n) f) : A 0=f := by
  rw [← H.tsum_eq,tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

private theorem scaledAlternatingSeries (A : ℕ→ℝ) (z m f : ℝ)
    (H : HasSum (fun n => (-z)^n*A n) f) :
    HasSum (fun n => (-z)^n*(m*A n)) (m*f) := by
  convert H.mul_left m using 1
  funext n
  ring

theorem actual_full_gaussian_exposure_moment_chain (S : SpectralPort ι)
    (M x a b d : ℝ) (hM : 0<M) (hx : 0<x) (ha : 0<a) (hb : 0<b)
    (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S) :
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    let P := measuredPoleCoefficient S M x a b
    let Q := measuredPairCoefficient S M x a b
    let N := measuredNuCoefficient S M x a b d hd hg
    ∃! r : ℝ, x+guideF S.dynamics 0<r ∧ rectangleCompliance a b r=8*Real.pi*guideWorkJ S.dynamics x a b ∧
      P 0=F ∧ Q 0=F ∧ N 0=F ∧ matchedRigidCoefficient M a b r 0=F ∧
      (∀ n : ℕ, n≠0 → P n>Q n ∧ Q n>N n ∧ N n>matchedRigidCoefficient M a b r n) ∧
      ∀ z ∈ Ioo (0:ℝ) (d/2),
        HasSum (fun n => (-z)^n*P n) (poleExposureKernel S M x a b z/z) ∧
        HasSum (fun n => (-z)^n*Q n) (pairKernelZ S.dynamics M x a b z/z) ∧
        HasSum (fun n => (-z)^n*N n) (complianceExposureKernel S M x a b z/z) ∧
        HasSum (fun n => (-z)^n*matchedRigidCoefficient M a b r n)
          (bareMatchedRigidResponse M a b r z/z) := by
  intro F P Q N
  have hd' : ∀ j ∈ S.dynamics.levels, d ≤ j.mass^2 := S.dynamics_gap d hg
  have hνF : pairCM M*(∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) 0 ∂exposureMeasure a b)=F :=
    literalCompliance_common_F S.dynamics M d x a b hd hd' hx.le ha.le hb.le
  have hScale : pairCM M*(8*Real.pi*guideWorkJ S.dynamics x a b)=F := by
    unfold pairCM F
    field_simp [Real.pi_ne_zero] <;> ring
  have hPositive : 0<pairCM M := by unfold pairCM; positivity
  obtain ⟨r,⟨hr,hR,hO⟩,_⟩ := actualNuRigidExposureCoefficient_strict S M x a b d hM hx ha hb hd hg hs
  obtain ⟨r₀,_,hU⟩ := real_measured_unique_rigid_control S.dynamics x a b d hx ha hb hd hd'
    (measuredSpread_implies_visible_levels S hs)
  have hRfloor : d≤r := by linarith [measuredGuide_origin_floor S d hd hg]
  have hZ := actual_exposure_nu_pair_pole_series S d x a b 0 hd hg hx.le ⟨le_rfl, half_pos hd⟩
  have eP : (∫ q, actualPoleRadial S (x+q.1+q.2) 0 ∂exposureMeasure a b) =
      ∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) 0 ∂exposureMeasure a b := by
    apply integral_congr_ae
    filter_upwards [exposure_support_inner a b] with q hq
    exact physical_pole_nu_zero_equal S (x+q.1+q.2) (by linarith [hq.1.1,hq.2.1])
  have eQ : (∫ q, loadedExposureResponse S x d 0 hd hg q ∂exposureMeasure a b) =
      ∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) 0 ∂exposureMeasure a b := by
    apply integral_congr_ae
    filter_upwards [exposure_support_inner a b] with q hq
    have hc : 0≤x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
    unfold loadedExposureResponse
    rw [dite_eq_left hc]
    exact physical_pair_nu_zero_equal S _ d hc hd hg
  have hP0 : P 0=F := by
    unfold P measuredPoleCoefficient
    rw [coefficient_at_zero hZ.2.1,eP,hνF]
  have hQ0 : Q 0=F := by
    unfold Q measuredPairCoefficient
    rw [coefficient_at_zero hZ.1,eQ,hνF]
  have hN0 : N 0=F := by
    unfold N measuredNuCoefficient
    rw [coefficient_at_zero hZ.2.2,hνF]
  have hR0 : matchedRigidCoefficient M a b r 0=F := by
    unfold matchedRigidCoefficient actualRigidExposureCoefficient
    change pairCM M*(averagedFeynmanPower 0 * rectangleCompliance a b r)=F
    rw [averagedFeynmanPower_zero,one_mul,hR,hScale]
  refine ⟨r,⟨hr,hR,hP0,hQ0,hN0,hR0,?_,?_⟩,
    fun t ht => (hU t ⟨ht.1,ht.2.1⟩).trans (hU r ⟨hr,hR⟩).symm⟩
  · intro n hn
    have H := actual_exposure_nu_pair_pole_coefficients_strict S d x a b hd hg hs hx.le ha hb n hn
    exact ⟨mul_lt_mul_of_pos_left H.2 hPositive,mul_lt_mul_of_pos_left H.1 hPositive,
      mul_lt_mul_of_pos_left (hO n hn) hPositive⟩
  · intro z hz
    have h := actual_exposure_nu_pair_pole_series S d x a b z hd hg hx.le ⟨hz.1.le,hz.2⟩
    have hLast := actualRigidExposureCoefficient_series a b r d z hd hRfloor
      (by rw [abs_of_pos hz.1]; linarith [hz.2])
    have hp := scaledAlternatingSeries _ z (pairCM M) _ h.2.1
    have hq := scaledAlternatingSeries _ z (pairCM M) _ h.1
    have hν := scaledAlternatingSeries _ z (pairCM M) _ h.2.2
    have hrig := scaledAlternatingSeries _ z (pairCM M) _ hLast
    refine ⟨?_,?_,?_,?_⟩
    · have e : poleExposureKernel S M x a b z/z =
          pairCM M*(∫ q, actualPoleRadial S (x+q.1+q.2) z ∂exposureMeasure a b) := by
        unfold poleExposureKernel pairCM
        exact (div_eq_iff hz.1.ne').2 (by ring)
      rw [e]
      exact hp
    · rw [loaded_exposure_response_div S M x a b d z hx.le hd hg hz.1]
      exact hq
    · have e : complianceExposureKernel S M x a b z/z =
          pairCM M*(∫ q, literalComplianceRadial S.dynamics (x+q.1+q.2) z ∂exposureMeasure a b) := by
        unfold complianceExposureKernel pairCM
        exact (div_eq_iff hz.1.ne').2 (by ring)
      rw [e]
      exact hν
    · have e : bareMatchedRigidResponse M a b r z/z =
          pairCM M*(∫ u, rectangleCompliance a b (r+shiftedPairMoment z u) ∂feynmanExposure) := by
        unfold bareMatchedRigidResponse
        exact (div_eq_iff hz.1.ne').2 (by ring)
      rw [e]
      exact hrig

#print axioms actual_full_gaussian_exposure_moment_chain
end SAQG.Full.Dynamics
