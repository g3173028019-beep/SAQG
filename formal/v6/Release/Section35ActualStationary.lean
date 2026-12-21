import Release.Section35StationaryReciprocity
import Release.ActualConversionProbability

/-! Original §35, lines 9222–9246: same two measured continuum lips,
same record measure and one rank-one response in both directions. -/
namespace SAQG.Release.Section35Stationary
open Filter Set MeasureTheory
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.ActualInverseMoments SAQG.Release.InverseMoments
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Release.HalfLineOptical SAQG.Release.ProfileThreshold
open SAQG.Release.ActualRecordConversionLip SAQG.Release.ActualIncidentConversionLip
open SAQG.Release.PrincipalValue SAQG.Release.RecordConversionProbability
open SAQG.Release.ActualConversionProbability
open SAQG.Release.ActualRecordInverseCalibration
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1450000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_same_body_forward_reverse_conversion (S : SpectralPort ι)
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
    let W := (F:ℂ)*K⁻¹-z₀⁻¹
    let u := η^2*τ+χ*s
    let c := η*τ
    let T := recordReduced u c W
    RetardedPresentation Q M F N →
    ∃ V : ℂ,
      Tendsto (fun ε : ℝ => recordT ν τ η χ (Boundary.denominator s ε 0))
        (𝓝[>] (0:ℝ)) (𝓝 T) ∧
      Tendsto (fun ε : ℝ => Boundary.stieltjes (incidentDensity bφ F H) s ε)
        (𝓝[>] (0:ℝ)) (𝓝 V) ∧
      (1+bare u c*free V W)*transition u c V W=bare u c ∧
      (∀ w∈({w₁,w₂} : Set ℝ),
        let B := scattering u c V W
        let fwd := (Real.sqrt (w/(w₁+w₂)) : ℂ)*B 1 0
        let rev := (Real.sqrt (w/(w₁+w₂)) : ℂ)*B 0 1
        fwd=rev ∧ Complex.normSq rev =
          (4*Real.pi^2*η^2*τ^2*(F*n)*w)/(Complex.normSq (1+T*V))) := by
  intro Q F P τ ν H w₁ w₂ n K z₀ W u c T hN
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
  have : IsProbabilityMeasure P := normalized_actual_clamped_probability Q hQ
  have hP : ∀ᵐ t ∂P, Q.minGap≤t := Measure.ae_smul_measure Q.gap _
  have hH : 0<H s := actual_spacelikeH_pos P Q.minGap s Q.gap_pos hs0.le hP
  have hn : 0<n := actual_halfDensity_pos S M x a b δ s hM hx ha hb hδ hg hv hd hs
  have hτ : 0<τ := one_div_pos.mpr (gapped_probability_inverse_pos P Q.minGap Q.gap_pos hP)
  have hce : c≠0 := mul_ne_zero hη hτ.ne'
  have hw₁ : 0<w₁ := by unfold w₁ gravWeight; positivity
  have hw₂ : 0≤w₂ := by unfold w₂ scalarWeight; positivity
  have hsum : 0<w₁+w₂ := add_pos_of_pos_of_nonneg hw₁ hw₂
  have he : (η:ℂ)^2*(τ:ℂ)*(1-(τ:ℂ)*W)-(χ:ℂ)*z₀ = T := by
    unfold T recordReduced u c z₀
    push_cast
    ring
  obtain ⟨hT,hIm⟩ := measured_recordT_lower_lip S M x a b δ s η χ
    hM hx ha hb hδ hg hv hd hs N hN
  change Tendsto _ _ (𝓝 ((η:ℂ)^2*(τ:ℂ)*(1-(τ:ℂ)*W)-(χ:ℂ)*z₀)) at hT
  change -((η:ℂ)^2*(τ:ℂ)*(1-(τ:ℂ)*W)-(χ:ℂ)*z₀).im=Real.pi*η^2*τ^2*(F*n) at hIm
  rw [he] at hT hIm
  have hhT : T.im<0 := by
    have hpos : 0<Real.pi*η^2*τ^2*(F*n) := by positivity
    linarith
  have hW₀ : -T.im=c^2*W.im := by simp [T,recordReduced,pow_two,Complex.mul_im]
  have hW : 0≤W.im := by
    have hc : 0<c^2 := sq_pos_of_ne_zero hce
    have h' : 0≤c^2*W.im := by linarith
    exact nonneg_of_mul_nonneg_right h' hc
  obtain ⟨r,_hr,hV⟩ := actual_incident_V_lower_lip S M x a b δ bφ s
    hM hx ha hb hδ hg hbφ hs0 hsφ
  let V := (principalValue (incidentDensity bφ F H) s r : ℂ) +
    ((Real.pi*(w₁+w₂):ℝ):ℂ)*Complex.I
  have hVi : V.im=Real.pi*(w₁+w₂) := by simp [V,Complex.mul_im]
  have hDen := optical_denominator_pos T V hhT (by rw [hVi]; positivity)
  have hDen' : denom u c V W≠0 := by
    change 1+T*V≠0
    intro h
    simp [h] at hDen
  refine ⟨V,hT,hV,(actual_two_orientation_transition u c V W hDen').1,?_⟩
  intro w hw B f g
  have hEq : w=w₁ ∨ w=w₂ := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw
  have hw0 : 0≤w := by
    rcases hEq with h|h
    · rw [h]; exact hw₁.le
    · rw [h]; exact hw₂
  have hWsum : w+(w₁+w₂-w)=w₁+w₂ := by ring
  have ⟨hFwd,hSq⟩ := actual_split_incident_reverse_probability u c V W w (w₁+w₂-w)
    hw0 (by rw [hWsum]; exact hsum) hW (by rw [hWsum]; exact hVi)
  simp only [hWsum] at hFwd hSq
  refine ⟨hFwd,?_⟩
  change Complex.normSq g = _ at hSq
  rw [hSq]
  change 4*(-T.im)*(Real.pi*w)/Complex.normSq (1+T*V) = _
  rw [hIm]
  ring

#print axioms original_same_body_forward_reverse_conversion
end
end SAQG.Release.Section35Stationary
