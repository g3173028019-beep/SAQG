import Release.ActualRecordConversionLip
import Release.ActualIncidentConversionLip
import Release.RecordConversionProbability

/-! Put both independently derived physical complex lips on the same
preparation. This proves the exact conversion formula is in [0,1];
it does not construct unrelated full nonlinear scattering wave operators. -/
namespace SAQG.Release.ActualConversionProbability
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.ActualInverseMoments SAQG.Release.InverseMoments
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.HalfLineOptical SAQG.Release.ProfileThreshold
open SAQG.Release.ActualRecordConversionLip SAQG.Release.ActualIncidentConversionLip
open SAQG.Release.PrincipalValue SAQG.Release.RecordConversionProbability
open SAQG.Release.ActualRecordInverseCalibration
open Filter Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_physical_conversion_lips_bound (S : SpectralPort ι)
    (M x a b δ bφ s η χ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (hv : ∀ i, 0<S.w i) (hd : Function.Injective (baseGap S))
    (hsφ : s≠bφ) (hbφ : 0≤bφ) (hs : 4*lowest S x<s) (hη : η≠0) (N : Measure ℝ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let τ := 1/moment P 0 0
    let ν := ENNReal.ofReal F • N
    let H := spacelikeH P
    let w₁ := gravWeight F H s
    let w₂ := scalarWeight bφ F H s
    let n := halfDensity (clampedRepresentative S x a b) M (4*lowest S x) s
    let K := fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s
    let z₀ : ℂ := -(s:ℂ)
    let T := (η:ℂ)^2*(τ:ℂ)*(1-(τ:ℂ)*((F:ℂ)*K⁻¹-z₀⁻¹))-(χ:ℂ)*z₀
    RetardedPresentation Q M F N →
    ∃ V : ℂ,
      Tendsto (fun ε : ℝ => recordT ν τ η χ (Boundary.denominator s ε 0))
        (𝓝[>] (0:ℝ)) (𝓝 T) ∧
      Tendsto (fun ε : ℝ => Boundary.stieltjes (incidentDensity bφ F H) s ε)
        (𝓝[>] (0:ℝ)) (𝓝 V) ∧
      0 < Complex.normSq (1+T*V) ∧
      (∀ w∈({w₁,w₂} : Set ℝ),
        sectorProbability T V w = (4*Real.pi^2*η^2*τ^2*(F*n)*w)/(Complex.normSq (1+T*V)) ∧
        0≤sectorProbability T V w ∧ sectorProbability T V w≤1) ∧
      (bφ<s → sectorProbability T V w₂ / sectorProbability T V w₁ =
        (1-bφ/s)^((5:ℝ)/2)/18) := by
  intro Q F P τ ν H w₁ w₂ n K z₀ T hN
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ
    hM hx ha hb hδ hg).1
  have hs0 : 0<s := by
    have hFirst : 0<lowest S x := by
      rw [lowest_eq S x hx]
      exact (loadedPort S x hx).positive _
    linarith
  have hQ : Q.mu univ≠0 := by
    intro h0
    unfold F MixedInverse.physicalInertia at hF
    simp [Measure.real_def,h0] at hF
  haveI : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hP : ∀ᵐ t ∂P, Q.minGap≤t := Measure.ae_smul_measure Q.gap _
  have hH : 0<H s := actual_spacelikeH_pos P Q.minGap s Q.gap_pos hs0.le hP
  have hn : 0<n := actual_halfDensity_pos S M x a b δ s hM hx ha hb hδ hg hv hd hs
  have hτ : 0<τ := one_div_pos.mpr (gapped_probability_inverse_pos P Q.minGap Q.gap_pos hP)
  have hw₁ : 0<w₁ := by unfold w₁ gravWeight; positivity
  have hw₂ : 0≤w₂ := by unfold w₂ scalarWeight; positivity
  have hsum : 0<w₁+w₂ := add_pos_of_pos_of_nonneg hw₁ hw₂
  obtain ⟨hT,hIm⟩ := measured_recordT_lower_lip S M x a b δ s η χ
    hM hx ha hb hδ hg hv hd hs N hN
  change -T.im=Real.pi*η^2*τ^2*(F*n) at hIm
  have hhT : T.im<0 := by
    have hpos : 0<Real.pi*η^2*τ^2*(F*n) := by positivity
    linarith
  obtain ⟨r,hr,hV⟩ := actual_incident_V_lower_lip S M x a b δ bφ s
    hM hx ha hb hδ hg hbφ hs0 hsφ
  let V := (principalValue (incidentDensity bφ F H) s r : ℂ) +
    ((Real.pi*(w₁+w₂):ℝ):ℂ)*Complex.I
  have hVi : V.im=Real.pi*(w₁+w₂) := by simp [V,Complex.mul_im]
  have hDen := optical_denominator_pos T V hhT (by rw [hVi]; positivity)
  refine ⟨V,hT,hV,hDen,?_ ,?_⟩
  · intro w hw
    have hEq : w=w₁ ∨ w=w₂ := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw
    have hw0 : 0≤w := by
      rcases hEq with h|h
      · rw [h]
        exact hw₁.le
      · rw [h]
        exact hw₂
    have hwS : w≤w₁+w₂ := by
      rcases hEq with h|h
      · rw [h]
        exact le_add_of_nonneg_right hw₂
      · rw [h]
        exact le_add_of_nonneg_left hw₁.le
    refine ⟨?_, sectorProbability_bounds T V w (w₁+w₂) hhT hsum hw0 hwS hVi⟩
    rw [sectorProbability,hIm]
    ring
  · intro h
    exact true_profile_channel_ratio T V bφ F s H hhT hF hs0 h hH.ne' hVi

#print axioms actual_physical_conversion_lips_bound
end
end SAQG.Release.ActualConversionProbability
