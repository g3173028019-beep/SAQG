import Dynamics.Section31SettledMass
import Dynamics.Section31ScannedPairResponse
import Dynamics.Section31BareRightScan

/-! Original (three:two-masses), on the same finite measured body. The
mass-coordinate primitive agrees with the actual held optical cut at each
settled load, even at the physical bare endpoint. Its ambient derivative
does not require extending the physical load off its nonnegative half-line. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open Set MeasureTheory Filter Section16PoleOnset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def settledMassPair (S : SpectralPort ι) (B : BaseFirstTwo S) (M s m : ℝ) : ℝ :=
  M/(8*Real.pi) *
    (windowTail (fun y => physicalLoadInverse S B y * physicalTailAmplitude S B s y) s m -
      physicalLoadInverse S B m * windowTail (physicalTailAmplitude S B s) s m)

def settledMassPulse (S : SpectralPort ι) (B : BaseFirstTwo S) (s m : ℝ) : ℝ :=
  (2/(s*matterVelocity s m))*windowTail (physicalTailAmplitude S B s) s m /
    physicalCutProjector S B m

private theorem mass_chart_at_real_range (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x d y : ℝ) (X : 0≤x) (D : 0≤d)
    (Y : y∈Icc (lowest S x) (lowest S (x+d)))
    (hv : ∀ i, 0<S.w i) (hDist : Function.Injective (baseGap S)) :
    ContinuousAt (physicalLoadInverse S B) y ∧
      ContinuousAt (physicalCutProjector S B) y := by
  have C : ContinuousOn (lowest S) (Icc x (x+d)) :=
    (lowest_lip_domain S).continuousOn.mono (fun _ T=>X.trans T.1)
  obtain ⟨c,U,E⟩ := intermediate_value_Icc (by linarith : x≤x+d) C Y
  rw [← E]
  obtain ⟨G,_,N,R,_⟩ := actual_first_chart_data S B c (X.trans U.1) hv hDist
  exact ⟨(load_chart_hasDerivAt S B.first (lowest S c) G N.ne').continuousAt,
    ((chart_slope_hasDerivAt S B.first (lowest S c) G N.ne').continuousAt.inv₀ R.ne')⟩

/-- The actual measured cut and its known pulse are the same
continuation in the measured mass coordinate, including at bare load. -/
theorem actual_settled_mass_pair_profile
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x a b δ s : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i, δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Function.Injective (baseGap S))
    (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X)) :
    let m := lowest S x
    let p := settledMassPulse S B s
    actualHeldPairDensity S M x a b s=settledMassPair S B M s m ∧
    HasDerivAt (settledMassPair S B M s)
      (-(M*s/(16*Real.pi))*matterVelocity s m*p m) m ∧
    ContinuousAt p m ∧
    p m=pulseAverage (fun u=>physicalCutProjector S B (m+(s/4-m)*u) /
      actualMatterSlope S B x) ∧ 0<p m ∧ p m<1 := by
  intro m p
  let C := physicalLoadInverse S B
  let r := physicalCutProjector S B
  let g := physicalTailAmplitude S B s
  let d := min a b
  have d0 : 0<d := lt_min A B₀
  have Mpos : 0<m := by
    unfold m
    rw [lowest_eq S x X]
    exact (loadedPort S x X).positive _
  have S0 : 0<s := by linarith [W.1]
  have V0 := matterVelocity_pos s m S0 W.1
  have Vc : Continuous (matterVelocity s) := by unfold matterVelocity; fun_prop
  have ytop : s/4≤lowest S (x+d) := by
    have H := (W.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    unfold d
    linarith
  have ygap : m<s/4 := by linarith [W.1]
  have RC (y : ℝ) (Y : y∈Icc m (s/4)) :
      ContinuousAt C y ∧ ContinuousAt r y :=
    mass_chart_at_real_range S B x d y X d0.le ⟨Y.1,Y.2.trans ytop⟩ hv hDist
  have l0 : m∈Icc m (s/4) := ⟨le_rfl,ygap.le⟩
  obtain ⟨cg,_,cn,cr,_⟩ := actual_first_chart_data S B x X hv hDist
  have rp : 0<r m := inv_pos.2 cr
  have dm : HasDerivAt C (r m)⁻¹ m := by
    unfold C physicalLoadInverse r physicalCutProjector
    rw [inv_inv]
    exact load_chart_hasDerivAt S B.first m cg cn.ne'
  have Cg : ContinuousAt g m := (RC _ l0).2.div Vc.continuousAt V0.ne'
  have MC : Measurable C := by
    unfold C physicalLoadInverse loadChart chartDen regularSum
    fun_prop
  have MG : Measurable g := by
    unfold g physicalTailAmplitude physicalCutProjector chartSlope chartDen regularSum regularSlope matterVelocity
    fun_prop
  have I : IntervalIntegrable g volume m (s/4) :=
    matter_velocity_weight_integrable r s m S0 W.1 (fun y Y=>(RC y Y).2.continuousWithinAt)
  have J : IntervalIntegrable (fun y=>C y*g y) volume m (s/4) := by
    have R : ContinuousOn (fun y=>C y*r y) (Icc m (s/4)) :=
      fun y Y=>((RC y Y).1.mul (RC y Y).2).continuousWithinAt
    have L := matter_velocity_weight_integrable _ s m S0 W.1 R
    convert L using 1
    funext y
    change C y*(r y/matterVelocity s y)=C y*r y/matterVelocity s y
    ring
  have Dt : HasDerivAt (windowTail g s) (-g m) m :=
    intervalIntegral.integral_hasDerivAt_left I MG.stronglyMeasurable.stronglyMeasurableAtFilter Cg
  have Dct : HasDerivAt (windowTail (fun y=>C y*g y) s) (-(C m*g m)) m :=
    intervalIntegral.integral_hasDerivAt_left J (MC.mul MG).stronglyMeasurable.stronglyMeasurableAtFilter
      (dm.continuousAt.mul Cg)
  have PE : actualHeldPairDensity S M x a b s=settledMassPair S B M s m := by
    have L := original_pair_cut_in_squared_mass_coordinate S B M x a b δ s M0 X A B₀ D G hv hDist W
    change actualHeldPairDensity S M x a b s=physicalPairLiteral S B M x s at L
    rw [L]
    have E : C m=x := chart_inverts_actual S B x X hv hDist
    change physicalPairLiteral S B M x s=
      M/(8*Real.pi)*(windowTail (fun y=>C y*g y) s m-C m*windowTail g s m)
    rw [E]
    change physicalPairLiteral S B M x s=pairWindowAtLoad s M C g (lowest S) x
    rw [pair_window_difference_of_primitives_is_literal s M C g (lowest S) x I J]
    unfold physicalPairLiteral
    rw [intervalIntegral.integral_of_le ygap.le,integral_Ioc_eq_integral_Ioo]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    change (C y-x)*r y/matterVelocity s y=(C y-x)*(r y/matterVelocity s y)
    ring
  have DER : HasDerivAt (settledMassPair S B M s)
      (-(M*s/(16*Real.pi))*matterVelocity s m*p m) m := by
    have L := (Dct.sub (dm.mul Dt)).const_mul (M/(8*Real.pi))
    convert L using 1
    · rfl
    · change -(M*s/(16*Real.pi))*matterVelocity s m*
        (2/(s*matterVelocity s m)*windowTail g s m/r m) =
        M/(8*Real.pi)*(-(C m*g m)-((r m)⁻¹*windowTail g s m+C m*(-g m)))
      field_simp [S0.ne',V0.ne',rp.ne',Real.pi_ne_zero]
      ring
  have Pc : ContinuousAt p m := by
    have C₀ : ContinuousAt (fun v=>2/(s*matterVelocity s v)) m :=
      continuousAt_const.div (Vc.continuousAt.const_mul s) (mul_ne_zero S0.ne' V0.ne')
    exact (C₀.mul Dt.continuousAt).div (RC m l0).2 rp.ne'
  have EQ : p m=pulseAverage (fun u=>r (m+(s/4-m)*u)/r m) := by
    unfold p settledMassPulse
    change 2/(s*matterVelocity s m)*windowTail g s m/r m=_
    unfold windowTail
    rw [intervalIntegral.integral_of_le ygap.le,integral_Ioc_eq_integral_Ioo]
    change (2/(s*matterVelocity s m))*(∫ y in Ioo m (s/4),r y/matterVelocity s y)/r m=_
    rw [actual_mass_tail_to_pulse_average r s m S0 W.1]
    unfold pulseAverage
    simp_rw [←mul_div_assoc,integral_div]
  have Rg (u : ℝ) (U : u∈Icc (0:ℝ) 1) : m+(s/4-m)*u∈Icc m (s/4) := by
    exact ⟨by linarith [mul_nonneg (sub_nonneg.2 ygap.le) U.1],
      by linarith [mul_le_mul_of_nonneg_left U.2 (sub_nonneg.2 ygap.le)]⟩
  have F : ContinuousOn (fun u=>r (m+(s/4-m)*u)/r m) (Icc (0:ℝ) 1) := by
    intro u U
    let L := fun t : ℝ=>m+(s/4-m)*t
    have Lc : ContinuousAt L u := by unfold L; fun_prop
    exact (((RC (L u) (Rg u U)).2.comp Lc).div_const (r m)).continuousWithinAt
  have L (u : ℝ) (U : u∈Ioo (0:ℝ) 1) :
      0<r (m+(s/4-m)*u)/r m ∧ r (m+(s/4-m)*u)/r m<1 := by
    have Ct : ContinuousOn (lowest S) (Icc x (x+d)) :=
      (lowest_lip_domain S).continuousOn.mono (fun _ T=>X.trans T.1)
    obtain ⟨c,Cc,E⟩ := intermediate_value_Icc (show x≤x+d by linarith) Ct
      ⟨(Rg u (Ioo_subset_Icc_self U)).1,(Rg u (Ioo_subset_Icc_self U)).2.trans ytop⟩
    have H : x<c := by
      apply Cc.1.lt_of_ne
      intro N
      rw [←N] at E
      linarith [mul_pos (sub_pos.2 ygap) U.1]
    obtain ⟨_,_,_,Q,_⟩ := actual_first_chart_data S B c (X.trans H.le) hv hDist
    have Q0 : 0<r (lowest S c) := inv_pos.2 Q
    have Q1 : r (lowest S c)<r m :=
      actual_matter_slope_strictly_falls S B hv hDist X (X.trans H.le) H
    rw [← E]
    exact ⟨div_pos Q0 rp,(div_lt_one rp).2 Q1⟩
  exact ⟨PE,DER,Pc,EQ,EQ.symm ▸ pulse_average_strict_unit_band _ F L⟩

/-- The exact finite same-body comparison, with both actual endpoint
lip measurements. The stable reference readouts use the same load/cut
and yield exactly 0 for the compliance cut and 1 for the trace pole. -/
theorem actual_settled_same_body_mass_comparison
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M xlo xhi a b δ s : ℝ)
    (M0 : 0<M) (X : 0≤xlo) (L : xlo<xhi) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i, δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Function.Injective (baseGap S))
    (W : ∀ x (T : x∈Icc xlo xhi),
      s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b (X.trans T.1))) :
    let ml := lowest S xlo
    let mh := lowest S xhi
    let p := settledMassPulse S B s
    let denom := M*(phi s ml-phi s mh)
    let pure := (actualHeldPairDensity S M xlo a b s-actualHeldPairDensity S M xhi a b s)/denom
    let dark := (bareComplianceReadout S a b δ s D G xlo-
      bareComplianceReadout S a b δ s D G xhi)/denom
    let bright := (barePoleReadout S M a b s A.le B₀.le xlo-
      barePoleReadout S M a b s A.le B₀.le xhi)/denom
    ml<mh ∧ 0<denom ∧
    pure=(∫ m in ml..mh,matterVelocity s m*p m)/(∫ m in ml..mh,matterVelocity s m) ∧
    dark=0 ∧ 0<pure ∧ pure<1 ∧ bright=1 := by
  intro ml mh p denom pure dark bright
  have ML : ml<mh := lowest_strictMonoOn S B hv hDist X (X.trans L.le) L
  have Lo : xlo∈Icc xlo xhi := ⟨le_rfl,L.le⟩
  have Hi : xhi∈Icc xlo xhi := ⟨L.le,le_rfl⟩
  have CW : ContinuousOn (lowest S) (Icc xlo xhi) :=
    (lowest_lip_domain S).continuousOn.mono (fun _ T=>X.trans T.1)
  have Z : 0<ml := by
    unfold ml
    rw [lowest_eq S xlo X]
    exact (loadedPort S xlo X).positive _
  have HS : 0<s := by linarith [(W xlo Lo).1]
  have HM : 4*mh<s := (W xhi Hi).1
  have Hphi : StrictAntiOn (phi s) (Icc ml mh) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro m hm
      have H : 4*m<s := by linarith [hm.2,HM]
      exact (bright_pole_strict_mass_derivatives s m HS H).1.continuousAt.continuousWithinAt
    · intro m hm
      have hm' := interior_subset hm
      have H : 4*m<s := by linarith [hm'.2,HM]
      rw [(bright_pole_strict_mass_derivatives s m HS H).1.deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.2 HS) (matterVelocity_pos s m HS H))
        (by positivity)
  have DP : 0<denom :=
    mul_pos M0 (sub_pos.2 (Hphi ⟨le_rfl,ML.le⟩ ⟨ML.le,le_rfl⟩ ML))
  have Profile (m : ℝ) (T : m∈Icc ml mh) :
      HasDerivAt (settledMassPair S B M s) (-(M*s/(16*Real.pi))*matterVelocity s m*p m) m ∧
        ContinuousAt p m ∧ 0<p m ∧ p m<1 := by
    obtain ⟨x,I,E⟩ := intermediate_value_Icc L.le CW T
    rw [←E]
    have Q := actual_settled_mass_pair_profile S B M x a b δ s M0 (X.trans I.1) A B₀ D G hv hDist (W x I)
    exact ⟨Q.2.1,Q.2.2.1,Q.2.2.2.2⟩
  have PC : ContinuousOn p (Icc ml mh) := fun m T=>(Profile m T).2.1.continuousWithinAt
  have R (m : ℝ) (T : m∈Icc ml mh) := (Profile m T).1
  have Bnd (m : ℝ) (T : m∈Ioo ml mh) := (Profile m (Ioo_subset_Icc_self T)).2.2
  have LoPair := (actual_settled_mass_pair_profile S B M xlo a b δ s M0 X
    A B₀ D G hv hDist (W xlo Lo)).1
  have HiPair := (actual_settled_mass_pair_profile S B M xhi a b δ s M0 (X.trans L.le)
    A B₀ D G hv hDist (W xhi Hi)).1
  have E : pure=(settledMassPair S B M s ml-settledMassPair S B M s mh)/denom := by
    unfold pure
    rw [LoPair,HiPair]
  have WA := settled_mass_bracket_is_positive_velocity_average (settledMassPair S B M s)
    p M s ml mh M0 HS ML HM PC R
  have SB := settled_pair_mass_contrast_strict_unit (settledMassPair S B M s)
    p M s ml mh M0 HS ML HM PC R Bnd
  have LF := actual_compliance_dark_poles_bright_in_window S B M xlo a b δ s X A B₀ D G (W xlo Lo)
  have HF := actual_compliance_dark_poles_bright_in_window S B M xhi a b δ s (X.trans L.le)
    A B₀ D G (W xhi Hi)
  have CD : dark=0 := by unfold dark bareComplianceReadout; rw [LF.1,HF.1,sub_self,zero_div]
  have PB : bright=1 := by
    unfold bright barePoleReadout
    rw [dite_eq_left X,dite_eq_left (X.trans L.le),LF.2,HF.2,←mul_sub]
    exact div_self DP.ne'
  exact ⟨ML,DP,E.trans WA,CD,(SB.1.trans_le E.symm.le),E.trans_lt SB.2,PB⟩

#print axioms actual_settled_mass_pair_profile
#print axioms actual_settled_same_body_mass_comparison
end
end SAQG.Full.Dynamics.Section31
