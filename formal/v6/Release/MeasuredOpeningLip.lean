import Release.MeasuredFirstOpening
import Release.ClosedFirstBandProfile
import Release.MovingPrincipalValue

/-! The vertical and moving timelike limits of the actual matched
pair response have the same finite negative value at its first edge. -/
namespace SAQG.Release.MeasuredOpeningLip
open SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedThresholdEdge
open SAQG.Release.MovingPrincipalValue SAQG.Release.PrincipalValue
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem same_response (Q : PositiveShearMeasure) (M : ℝ) (z : ℂ) :
    clampedComplex Q M z = pairResponseComplex Q M z := by
  unfold clampedComplex pairResponseComplex
  rw [integral_const_mul]
  ring

/-- Closed-slab physical response limit. Local Lipschitzness of the
actual weighted density is used genuinely in the moving PV; a
fixed-energy vertical limit alone is not substituted for it. -/
theorem actual_moving_pair_lip_edge (S : SpectralPort ι) (M x a b δ lo r : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hLo : 0 < lo) (hr : 0 < r)
    (p : ℝ → ℝ) (hpm : Measurable p) (L : ℝ≥0) (hZero : weightedSpectralDensity p lo = 0)
    (hLip : LipschitzOnWith L (weightedSpectralDensity p) (Icc (lo-2*r) (lo+2*r))) :
    let Q := mixedExposureShearMeasure S x a b δ hx hd hg
    p =ᵐ[volume] spectralDensity Q →
    (∀ᵐ y ∂Q.mu, lo < y) →
    ∃ Kstar : ℝ, Kstar < 0 ∧
      (∀ s : ℝ, |s-lo| < r →
        Tendsto (fun ε : ℝ => clampedComplex Q M (Boundary.denominator s ε 0))
          (𝓝[>] (0:ℝ)) (𝓝 (pairLipValue p M s r))) ∧
      Tendsto (fun h : ℝ => pairLipValue p M (lo+h) r)
        (𝓝[>] (0:ℝ)) (𝓝 (Kstar:ℂ)) := by
  intro Q hp hSupp
  let w := weightedSpectralDensity p
  let J := Icc (lo-2*r) (lo+2*r)
  have hL0 : 0 ≤ (L:ℝ) := L.2
  have hW : Measurable w := measurable_id.mul hpm
  have hTw := weightedSpectralDensity_integrable_tail Q p hp
  have hJ : J ∈ 𝓝 lo := Icc_mem_nhds (by linarith) (by linarith)
  have hmid : lo ∈ J := ⟨by linarith,by linarith⟩
  have hLoc (s : ℝ) (hs : |s-lo|<r) (y : ℝ) (hy : |y-s|<r) :
      |w y-w s| ≤ (L:ℝ)*|y-s| := by
    have hs' := abs_lt.mp hs
    have hy' := abs_lt.mp hy
    have hjs : s ∈ J := ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
    have hjy : y ∈ J := ⟨by linarith [hs'.1,hy'.1],by linarith [hs'.2,hy'.2]⟩
    simpa only [Real.dist_eq] using hLip.dist_le_mul y hjy s hjs
  have hAt (s : ℝ) (hs : |s-lo| < r) :
      Tendsto (fun ε : ℝ => clampedComplex Q M (Boundary.denominator s ε 0))
        (𝓝[>] (0:ℝ)) (𝓝 (pairLipValue p M s r)) := by
    apply (mixedPair_full_lowerLip S M x a b δ s r L hx hd hg p hpm hp hr hL0
      (hLoc s hs)).congr'
    exact .of_forall fun ε => (same_response Q M _).symm
  have hAt0 := hAt lo (by simpa only [sub_self,abs_zero] using hr)
  have hEdgeBound : ∀ᵐ y ∂volume.restrict (Ioo lo (lo+r)), y*p y ≤ (L:ℝ)*(y-lo) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo lo (lo+r)) measurableSet_Ioo]
      with y hy
    have hY : |y-lo|<r := by rw [abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
    have hL := hLoc lo (by simpa only [sub_self,abs_zero] using hr) y hY
    change |w y-w lo| ≤ (L:ℝ)*|y-lo| at hL
    rw [show w lo=0 from hZero,sub_zero,abs_of_pos (sub_pos.mpr hy.1)] at hL
    exact (le_abs_self (w y)).trans hL
  have hEdge := clamped_edge_integrable Q lo r L hLo hr (mixedExposure_ac S x a b δ hx hd hg)
    hSupp p hp hEdgeBound
  have hF := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg).1
  have hMass : Q.mu ≠ 0 := by
    intro hz
    change 0 < MixedInverse.physicalInertia Q M at hF
    unfold MixedInverse.physicalInertia at hF
    simp [hz,Measure.real] at hF
  obtain ⟨Kstar,hK,hVert⟩ := clamped_edge_negative Q M lo hM hLo hMass hSupp hEdge
  have hBot : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hEq : pairLipValue p M lo r = (Kstar:ℂ) := tendsto_nhds_unique hAt0 hVert
  have hWp : ContinuousAt w lo := (hLip.continuousOn lo hmid).continuousAt hJ
  have hPV := principalValue_continuousAt w lo r hr hW L hLip hTw
  have hPart₁ : ContinuousAt (fun s : ℝ => (PrincipalValue.principalValue w s r:ℂ)) lo :=
    Complex.continuous_ofReal.continuousAt.comp hPV
  have hPart₂ : ContinuousAt (fun s : ℝ => (↑(Real.pi*w s):ℂ)*Complex.I) lo :=
    (Complex.continuous_ofReal.continuousAt.comp (hWp.const_mul Real.pi)).mul_const Complex.I
  have hFactor : ContinuousAt (fun s : ℝ => (-(s:ℂ))*((M/(32*Real.pi^2):ℝ):ℂ)) lo := by fun_prop
  have hPVc : ContinuousAt (fun s : ℝ => pairLipValue p M s r) lo :=
    hFactor.mul (hPart₁.add hPart₂)
  have hE : Tendsto (fun h : ℝ => lo+h) (𝓝 (0:ℝ)) (𝓝 lo) := by
    have hc : ContinuousAt (fun h : ℝ => lo+h) 0 := by fun_prop
    simpa only [add_zero] using hc.tendsto
  have hMoving := (hPVc.tendsto.comp hE).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  rw [hEq] at hMoving
  exact ⟨Kstar,hK,hAt,hMoving⟩

#print axioms actual_moving_pair_lip_edge

end
end SAQG.Release.MeasuredOpeningLip
