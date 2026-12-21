import Dynamics.OrderedPairSlopeMoment
import Dynamics.OrderFullExposureSeries

/-! §17: integration of the exact microscopic slope using the actual physical load rectangle. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actualMeasuredPairCoefficient_radial (S : SpectralPort ι) (M x a b d : ℝ)
    (hx : 0≤x) (hd : 0<d) (hg : ∀ i, d≤S.mass i^2) :
    measuredPairCoefficient S M x a b 1 =
      pairCM M*(∫ q, (∫ L in Ioi (0:ℝ),
        L*(deriv (compressedPort S.dynamics (x+q.1+q.2)) L)^2) ∂exposureMeasure a b) := by
  unfold measuredPairCoefficient actualPairExposureCoefficient
  congr 1
  apply integral_congr_ae
  filter_upwards [rectanglePhysicalLoad_ae x a b hx] with q hq
  rw [actualFixedPairCoefficient_radial S _ d hd hg, hq]

theorem actualThreeExposureRightSlopes (S : SpectralPort ι) (M x a b d : ℝ)
    (hM : 0<M) (hx : 0<x) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i, d≤S.mass i^2) (hs : baseVisibleSpread S) :
    let F := M*guideWorkJ S.dynamics x a b/(4*Real.pi)
    let P := -(measuredPoleCoefficient S M x a b 1)
    let Q := -(pairCM M*(∫ q, (∫ L in Ioi (0:ℝ),
      L*(deriv (compressedPort S.dynamics (x+q.1+q.2)) L)^2) ∂exposureMeasure a b))
    let N := -(measuredNuCoefficient S M x a b d hd hg 1)
    Tendsto (fun z => (poleExposureKernel S M x a b z/z-F)/z) (𝓝[>] (0:ℝ)) (𝓝 P) ∧
    Tendsto (fun z => (pairKernelZ S.dynamics M x a b z/z-F)/z) (𝓝[>] (0:ℝ)) (𝓝 Q) ∧
    Tendsto (fun z => (complianceExposureKernel S M x a b z/z-F)/z) (𝓝[>] (0:ℝ)) (𝓝 N) ∧
    P<Q ∧ Q<N := by
  dsimp only
  rw [← actualMeasuredPairCoefficient_radial S M x a b d hx.le hd hg]
  obtain ⟨r,⟨_,_,hP,hQ,hN,_,ho,hz⟩,_⟩ :=
    actual_full_gaussian_exposure_moment_chain S M x a b d hM hx ha hb hd hg hs
  have p := normalized_first_response_coefficient _ _ _ (half_pos hd) (fun z h => (hz z h).1)
  have q := normalized_first_response_coefficient _ _ _ (half_pos hd) (fun z h => (hz z h).2.1)
  have n := normalized_first_response_coefficient _ _ _ (half_pos hd) (fun z h => (hz z h).2.2.1)
  rw [hP] at p
  rw [hQ] at q
  rw [hN] at n
  have osh := ho 1 one_ne_zero
  exact ⟨p,q,n,neg_lt_neg osh.1,neg_lt_neg osh.2.1⟩

#print axioms actualMeasuredPairCoefficient_radial
#print axioms actualThreeExposureRightSlopes
end SAQG.Full.Dynamics
