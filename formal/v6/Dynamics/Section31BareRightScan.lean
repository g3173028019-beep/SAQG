import Dynamics.Section31ScannedPairResponse
import Dynamics.Section31ActualSpectralSum
import Dynamics.Section31ActualTwoLevel
import Dynamics.Section31TwoLevelPredictions
import Dynamics.LoadedBranchChart

/-! The original held-load experiment starts at the actual bare endpoint.
No negative-load spectrum, or ordinary interior derivative at zero, is used. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MeasuredFirstBranch
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart SAQG.Full.Dynamics.LoadedBranches
open SAQG.Full.Dynamics.LoadedBranchChart
open Set Filter MeasureTheory Function Section16PoleOnset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev bareLoadDomain : Set ℝ := Ici 0

/-- The physical right derivative uses the measured loaded weight even
at the bare endpoint. The C² extension is used only via its physical germ. -/
theorem bare_chart_matter_hasDerivWithinAt
    (S : SpectralPort ι) (B : BaseFirstTwo S) (t : ℝ) (ht : 0≤t)
    (hv : ∀ i,0<S.w i) (hD : Injective (baseGap S)) :
    HasDerivWithinAt (lowest S) (actualMatterSlope S B t) bareLoadDomain t := by
  obtain ⟨f,_,E,D⟩ := actual_lowest_local_chart S B t ht hv hD
  have H := D.hasDerivWithinAt.congr_of_eventuallyEq_of_mem E.symm ht
  unfold actualMatterSlope
  rw [chart_inverse_slope_weight S B t ht hv hD]
  exact H

def bareFirstWindow (S : SpectralPort ι) (B : BaseFirstTwo S) (a b s t : ℝ) : Prop :=
  ∃ ht : 0≤t, s∈Ioo (4*lowest S t) (firstWindowUpper S B t a b ht)

private theorem bare_mass_chart_continuity
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x d y : ℝ) (X : 0≤x) (D : 0≤d)
    (Y : y∈Icc (lowest S x) (lowest S (x+d)))
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    ContinuousAt (physicalLoadInverse S B) y ∧ ContinuousAt (physicalCutProjector S B) y := by
  have C : ContinuousOn (lowest S) (Icc x (x+d)) :=
    (lowest_lip_domain S).continuousOn.mono (fun _ J=>X.trans J.1)
  obtain ⟨c,U,E⟩ := intermediate_value_Icc (by linarith : x≤x+d) C Y
  rw [← E]
  obtain ⟨G,_,D₁,D₂,_⟩ := actual_first_chart_data S B c (X.trans U.1) hv hDist
  exact ⟨(load_chart_hasDerivAt S B.first (lowest S c) G D₁.ne').continuousAt,
    (chart_slope_hasDerivAt S B.first (lowest S c) G D₁.ne').continuousAt.inv₀ D₂.ne'⟩

private theorem bare_tail_data
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x a b s : ℝ)
    (X : 0≤x) (A : 0<a) (B₀ : 0<b)
    (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X))
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let y := lowest S x
    let g := physicalTailAmplitude S B s
    0<s ∧ ContinuousAt (physicalLoadInverse S B) y ∧ ContinuousAt g y ∧
      IntervalIntegrable g volume y (s/4) ∧
      IntervalIntegrable (fun v=>physicalLoadInverse S B v*g v) volume y (s/4) := by
  intro y g
  have M0 : 0<y := by
    unfold y
    rw [lowest_eq S x X]
    exact (loadedPort S x X).positive _
  have S0 : 0<s := by linarith [W.1]
  let d := min a b
  have dd : 0<d := lt_min A B₀
  have Y : s/4≤lowest S (x+d) := by
    have U := (W.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    unfold d
    linarith
  have C (u : ℝ) (U : u∈Icc y (s/4)) :=
    bare_mass_chart_continuity S B x d u X dd.le ⟨U.1,U.2.trans Y⟩ hv hDist
  have T : y∈Icc y (s/4) := ⟨le_rfl,by linarith [W.1]⟩
  have I : IntervalIntegrable g volume y (s/4) :=
    matter_velocity_weight_integrable _ _ _ S0 W.1 (fun t U=>(C t U).2.continuousWithinAt)
  have J : IntervalIntegrable (fun v=>physicalLoadInverse S B v*g v) volume y (s/4) := by
    have H : ContinuousOn (fun v=>physicalLoadInverse S B v*physicalCutProjector S B v)
        (Icc y (s/4)) := fun t U=>((C t U).1.mul (C t U).2).continuousWithinAt
    have E := matter_velocity_weight_integrable _ _ _ S0 W.1 H
    convert E using 1
    funext v
    change physicalLoadInverse S B v*(physicalCutProjector S B v/matterVelocity s v) = _
    ring
  have Ct : ContinuousAt g y := (C y T).2.div
      ((show Continuous (matterVelocity s) by unfold matterVelocity; fun_prop).continuousAt)
      (matterVelocity_pos s y S0 W.1).ne'
  exact ⟨S0,(C y T).1,Ct,I,J⟩

/-- Exact first and iterated second right derivatives of the original
actual clamped pair absorption, at fixed s and fixed station loads. -/
theorem original_pair_bare_right_scan_derivatives
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M a b δ s : ℝ) (M0 : 0<M) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (N : ∀ᶠ t in 𝓝[bareLoadDomain] 0, bareFirstWindow S B a b s t) :
    let m := lowest S 0
    let r := actualMatterSlope S B 0
    let g := physicalTailAmplitude S B s
    let ρ := fun t=>actualHeldPairDensity S M t a b s
    HasDerivWithinAt ρ (-(M/(8*Real.pi))*windowTail g s m) bareLoadDomain 0 ∧
    HasDerivWithinAt (derivWithin ρ bareLoadDomain) (M/(8*Real.pi)*r^2/matterVelocity s m) bareLoadDomain 0 := by
  intro m r g ρ
  let C := physicalLoadInverse S B
  let f := pairWindowAtLoad s M C g (lowest S)
  have hzero : (0:ℝ)∈bareLoadDomain := by simp [bareLoadDomain]
  obtain ⟨H0,W0⟩ := N.self_of_nhdsWithin hzero
  have HC : Measurable C := by
    unfold C physicalLoadInverse loadChart chartDen regularSum
    fun_prop
  have HG : Measurable g := by
    unfold g physicalTailAmplitude physicalCutProjector chartSlope chartDen regularSum regularSlope matterVelocity
    fun_prop
  have EQ : ρ =ᶠ[𝓝[bareLoadDomain] 0] f := by
    filter_upwards [N] with t T
    obtain ⟨Tx,Tw⟩ := T
    obtain ⟨_,_,_,I,J⟩ := bare_tail_data S B t a b s Tx A B₀ Tw hv hDist
    have L := original_pair_cut_in_squared_mass_coordinate S B M t a b δ s M0 Tx A B₀
      D G hv hDist Tw
    change ρ t=physicalPairLiteral S B M t s at L
    change ρ t=pairWindowAtLoad s M C g (lowest S) t
    rw [L,pair_window_difference_of_primitives_is_literal s M C g (lowest S) t I J]
    unfold physicalPairLiteral
    rw [intervalIntegral.integral_of_le (by linarith [Tw.1]),integral_Ioc_eq_integral_Ioo]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    unfold C g physicalTailAmplitude
    ring
  let Q := fun t : ℝ=>-(M/(8*Real.pi))*windowTail g s (lowest S t)
  have DER (t : ℝ) (T : 0≤t)
      (W' : s∈Ioo (4*lowest S t) (firstWindowUpper S B t a b T)) :
      HasDerivWithinAt f (Q t) bareLoadDomain t := by
    obtain ⟨_,A₁,A₂,I,J⟩ := bare_tail_data S B t a b s T A B₀ W' hv hDist
    have L : HasDerivAt (windowTail g s) (-g (lowest S t)) (lowest S t) :=
      intervalIntegral.integral_hasDerivAt_left I
        HG.stronglyMeasurable.stronglyMeasurableAtFilter A₂
    have R : HasDerivAt (windowTail (fun v=>C v*g v) s) (-(C (lowest S t)*g (lowest S t))) (lowest S t) :=
      intervalIntegral.integral_hasDerivAt_left J
        (HC.mul HG).stronglyMeasurable.stronglyMeasurableAtFilter (A₁.mul A₂)
    have Dm := bare_chart_matter_hasDerivWithinAt S B t T hv hDist
    have F := ((R.comp_hasDerivWithinAt t Dm).sub
      ((hasDerivAt_id t).hasDerivWithinAt.mul (L.comp_hasDerivWithinAt t Dm))).const_mul (M/(8*Real.pi))
    convert F using 1
    · rfl
    · have E := chart_inverts_actual S B t T hv hDist
      unfold Q
      simp only [C,physicalLoadInverse,E,id_eq,one_mul,Function.comp_apply]
      ring
  have DF : derivWithin f bareLoadDomain =ᶠ[𝓝[bareLoadDomain] 0] Q := by
    filter_upwards [N] with t ⟨T,TW⟩
    exact (DER t T TW).derivWithin (uniqueDiffOn_Ici 0 t T)
  refine ⟨(DER 0 H0 W0).congr_of_eventuallyEq_of_mem EQ hzero,?_⟩
  obtain ⟨_,_,R,I,_⟩ := bare_tail_data S B 0 a b s H0 A B₀ W0 hv hDist
  have L : HasDerivAt (windowTail g s) (-g m) m :=
    intervalIntegral.integral_hasDerivAt_left I HG.stronglyMeasurable.stronglyMeasurableAtFilter R
  have dQ := (L.comp_hasDerivWithinAt 0 (bare_chart_matter_hasDerivWithinAt S B 0 H0 hv hDist)).const_mul
    (-(M/(8*Real.pi)))
  convert dQ.congr_of_eventuallyEq_of_mem (EQ.derivWithin.trans DF) hzero using 1
  rw [show g m=r/matterVelocity s m from rfl]
  change M/(8*Real.pi)*r^2/matterVelocity s m=-(M/(8*Real.pi))*(-(r/matterVelocity s m)*r)
  ring

/-- The dark and pole curves are the original two measured responses,
not artificially chosen functions with prescribed Taylor coefficients. -/
def bareComplianceReadout (S : SpectralPort ι) (a b δ s : ℝ) (D : 0<δ)
    (G : ∀ i,δ≤S.mass i^2) (t : ℝ) : ℝ :=
  ∫ r, ∫ y, Section16Reciprocal.lowerLipStrength s (y+t+r.1+r.2)
    ∂(guideCDF S.dynamics δ D (S.dynamics_gap δ G)).measure ∂exposureMeasure a b

def barePoleReadout (S : SpectralPort ι) (M a b s : ℝ) (A : 0≤a) (B₀ : 0≤b) (t : ℝ) : ℝ :=
  if H : 0≤t then poleTraceDensity S M t a b H A B₀ s else 0

theorem original_compliance_pole_bare_right_scan_derivatives
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M a b δ s : ℝ) (A : 0<a) (B₀ : 0<b) (D : 0<δ) (G : ∀ i,δ≤S.mass i^2)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (N : ∀ᶠ t in 𝓝[bareLoadDomain] 0, bareFirstWindow S B a b s t) :
    let m := lowest S 0
    let r := actualMatterSlope S B 0
    let k := measuredCurvatureSum S 0 le_rfl
    let v := matterVelocity s m
    let ν := bareComplianceReadout S a b δ s D G
    let p := barePoleReadout S M a b s A.le B₀.le
    HasDerivWithinAt ν 0 bareLoadDomain 0 ∧
    HasDerivWithinAt (derivWithin ν bareLoadDomain) 0 bareLoadDomain 0 ∧
    HasDerivWithinAt p (M*(-s*v/(16*Real.pi))*r) bareLoadDomain 0 ∧
    HasDerivWithinAt (derivWithin p bareLoadDomain)
      (M*r^2/(8*Real.pi*v)-(M*s*v/(16*Real.pi))*k) bareLoadDomain 0 := by
  intro m r k v ν p
  have hzero : (0:ℝ)∈bareLoadDomain := by simp [bareLoadDomain]
  obtain ⟨H0,W0⟩ := N.self_of_nhdsWithin hzero
  have m0 : 0<m := by
    unfold m
    rw [lowest_eq S 0 H0]
    exact (loadedPort S 0 H0).positive _
  have s0 : 0<s := by linarith [W0.1]
  let f := fun t=>M*Section16PoleOnset.phi s (lowest S t)
  have Eν : ν =ᶠ[𝓝[bareLoadDomain] 0] fun _ : ℝ=>0 := by
    filter_upwards [N] with t ⟨T,TW⟩
    exact (actual_compliance_dark_poles_bright_in_window S B M t a b δ s T A B₀ D G TW).1
  have Ep : p =ᶠ[𝓝[bareLoadDomain] 0] f := by
    filter_upwards [N] with t ⟨T,TW⟩
    unfold p barePoleReadout
    rw [dite_eq_left T]
    exact (actual_compliance_dark_poles_bright_in_window S B M t a b δ s T A B₀ D G TW).2
  have Dν₀ := (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt (s:=bareLoadDomain)
  have Eν' : derivWithin ν bareLoadDomain =ᶠ[𝓝[bareLoadDomain] 0] fun _ : ℝ=>0 := by
    filter_upwards [Eν.derivWithin,self_mem_nhdsWithin] with t T ht
    exact T.trans ((hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht))
  let p' := fun y : ℝ=>-s*matterVelocity s y/(16*Real.pi)
  let q := fun t : ℝ=>M*(p' (lowest S t)*actualMatterSlope S B t)
  have DF (t : ℝ) (T : 0≤t) (W : 4*lowest S t<s) :
      HasDerivWithinAt f (q t) bareLoadDomain t := by
    have L := (bright_pole_strict_mass_derivatives s (lowest S t) s0 W).1
    exact (L.comp_hasDerivWithinAt t (bare_chart_matter_hasDerivWithinAt S B t T hv hDist)).const_mul M
  have DF' : derivWithin f bareLoadDomain =ᶠ[𝓝[bareLoadDomain] 0] q := by
    filter_upwards [N] with t ⟨T,TW⟩
    exact (DF t T TW.1).derivWithin (uniqueDiffOn_Ici 0 t T)
  have dp' := (bright_pole_strict_mass_derivatives s m s0 W0.1).2
  have dR := (actual_matter_spectral_sum_right S B 0 H0 hv hDist).1
  have dM := bare_chart_matter_hasDerivWithinAt S B 0 H0 hv hDist
  have dq := (((dp'.comp_hasDerivWithinAt 0 dM).mul dR).const_mul M)
  refine ⟨Dν₀.congr_of_eventuallyEq_of_mem Eν hzero,
    Dν₀.congr_of_eventuallyEq_of_mem Eν' hzero,?_,?_⟩
  · have H := (DF 0 H0 W0.1).congr_of_eventuallyEq_of_mem Ep hzero
    convert H using 1
    change M*(-s*v/(16*Real.pi))*r=M*((-s*v/(16*Real.pi))*r)
    ring
  · convert dq.congr_of_eventuallyEq_of_mem (Ep.derivWithin.trans DF') hzero using 1
    change M*r^2/(8*Real.pi*v)-(M*s*v/(16*Real.pi))*k=
      M*((1/(8*Real.pi*v)*r)*r+(-s*v/(16*Real.pi))*k)
    ring


private theorem second_loaded_mass_two_level_bare_label
    (S : SpectralPort (Fin 2)) (m Δ : ℝ) (D : 0<Δ)
    (L : baseGap S 0=m) (U : baseGap S 1=m+Δ)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) (t : ℝ) (T : 0≤t) :
    let B := twoBaseFirst S m Δ D L U
    (loadedPort S t T).mass (secondIndex S B t T)=branch S hv hDist 1 t := by
  intro B
  let e := physicalLabels S hv hDist t
  let P := loadedPort S t T
  let k := firstIndex S t T
  let j := secondIndex S B t T
  have E (i : Fin 2) : branch S hv hDist i t=P.mass (e i) := branch_eq S hv hDist i T
  have Bare : baseGap S 0<baseGap S 1 := by rw [L,U]; linarith
  have Br : branch S hv hDist 0 t<branch S hv hDist 1 t := by
    rcases T.eq_or_lt with h|h
    · rw [←h,branch_zero,branch_zero]
      exact Bare
    · exact ((branch_in_sector S hv hDist 0 h).2 1 Bare).trans (branch_in_sector S hv hDist 1 h).1
  have K : e 0=k := by
    obtain ⟨i,H⟩ := e.surjective k
    fin_cases i
    · exact H
    · have H' : e 1=k := H
      rw [E 0,E 1,H'] at Br
      exact False.elim (Br.not_ge (firstIndex_min S t T (e 0)))
  have J : e 1=j := by
    obtain ⟨i,H⟩ := e.surjective j
    fin_cases i
    · exact False.elim ((secondIndex_spec S B t T).1 (H.symm.trans K))
    · exact H
  change P.mass j=branch S hv hDist 1 t
  rw [E 1,J]

/-- The actual common two-level frequency assignment persists in a
right neighbourhood of the physical bare load, by both branch charts. -/
theorem bare_two_level_window_persists
    (S : SpectralPort (Fin 2)) (m Δ a b s : ℝ) (D : 0<Δ)
    (L : baseGap S 0=m) (U : baseGap S 1=m+Δ)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) (A : 0<a) (B₀ : 0<b)
    (W : s∈Ioo (4*lowest S 0) (firstWindowUpper S (twoBaseFirst S m Δ D L U) 0 a b le_rfl)) :
    ∀ᶠ t in 𝓝[bareLoadDomain] 0, bareFirstWindow S (twoBaseFirst S m Δ D L U) a b s t := by
  let B := twoBaseFirst S m Δ D L U
  let h := fun t=>min (min (4*lowest S (t+min a b))
    ((Real.sqrt (lowest S t)+Real.sqrt (branch S hv hDist 1 t))^2))
    (4*((S.T 0)⁻¹+t))
  have E (t : ℝ) (T : 0≤t) : firstWindowUpper S B t a b T=h t := by
    unfold firstWindowUpper h
    rw [second_loaded_mass_two_level_bare_label S m Δ D L U hv hDist t T]
  have C : ContinuousWithinAt (lowest S) bareLoadDomain 0 :=
    (bare_chart_matter_hasDerivWithinAt S B 0 le_rfl hv hDist).continuousWithinAt
  have C₁' : ContinuousAt (fun t=>lowest S (t+min a b)) 0 := by
    have hc := (lowest_hasDerivAt S B (min a b) (lt_min A B₀) hv hDist).continuousAt
    have ht : ContinuousAt (fun t : ℝ=>t+min a b) 0 := by fun_prop
    exact hc.comp_of_eq ht (by simp)
  obtain ⟨f,F,EF,_⟩ := physical_branch_local_chart S hv hDist 1 0 le_rfl
  have C₂ : ContinuousWithinAt (branch S hv hDist 1) bareLoadDomain 0 :=
    F.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem EF.symm (by simp [bareLoadDomain])
  have C₁ : ContinuousWithinAt (fun t=>lowest S (t+min a b)) bareLoadDomain 0 := C₁'.continuousWithinAt
  have H : ContinuousWithinAt h bareLoadDomain 0 :=
    ((C₁.const_mul 4).min ((C.sqrt.add C₂.sqrt).pow 2)).min
      ((continuous_const.add continuous_id).continuousAt.continuousWithinAt.const_mul 4)
  have H₀ : ∀ᶠ t in 𝓝[bareLoadDomain] 0,4*lowest S t<s :=
    (C.const_mul 4) (Iio_mem_nhds W.1)
  have H₁ : ∀ᶠ t in 𝓝[bareLoadDomain] 0,s<h t := H (Ioi_mem_nhds ((E 0 le_rfl) ▸ W.2))
  filter_upwards [self_mem_nhdsWithin,H₀,H₁] with t T U V
  exact ⟨T,⟨U,(E t T).symm ▸ V⟩⟩

/-- All six original calibrated readouts for the same measured, equal-dressed
weight two-level experiment, with true first and second right derivatives.
The dark result remains conditional on the same isolated pressure/receiver channel. -/
theorem original_two_level_bare_actual_pulse_and_012
    (S : SpectralPort (Fin 2)) (M m Δ δ : ℝ)
    (M0 : 0<M) (m0 : 0<m) (D : 0<Δ) (DM : Δ<2*m)
    (L : baseGap S 0=m) (U : baseGap S 1=m+Δ) (W : ∀ i,S.w i=1/2)
    (d0 : 0<δ) (G : ∀ i,δ≤S.mass i^2) :
    let B := twoBaseFirst S m Δ D L U
    let s := 4*m+Δ
    let r := actualMatterSlope S B 0
    let v := matterVelocity s (lowest S 0)
    let ν := bareComplianceReadout S Δ Δ δ s d0 G
    let ρ := fun t=>actualHeldPairDensity S M t Δ Δ s
    let p := barePoleReadout S M Δ Δ s D.le D.le
    let P := fun f : ℝ→ℝ=>-16*Real.pi/(M*s*v)*(derivWithin f bareLoadDomain 0/r)
    let T := fun f : ℝ→ℝ=>8*Real.pi*v/(M*r^2)*derivWithin (derivWithin f bareLoadDomain) bareLoadDomain 0
    P ν=0 ∧ (3/5<P ρ ∧ P ρ<2/3) ∧ P p=1 ∧ (T ν,T ρ,T p)=(0,1,2) := by
  intro B s r v ν ρ p P T
  have hv (i : Fin 2) : 0<S.w i := by rw [W]; norm_num
  have hDist := physical_two_distinct_visible_base S m Δ D L U
  have N0 := actual_two_level_entire_probe_window S m Δ m0 D DM L U W
  have N := bare_two_level_window_persists S m Δ Δ Δ s D L U hv hDist D D N0
  have DP := original_pair_bare_right_scan_derivatives S B M Δ Δ δ s M0 D D d0 G hv hDist N
  have DC := original_compliance_pole_bare_right_scan_derivatives S B M Δ Δ δ s D D d0 G hv hDist N
  obtain ⟨R,K,_⟩ := actual_two_level_right_curvature_value S m Δ D L U W
  have F := (physical_two_level_first_pulse_ratio S m Δ D L U W).1
  have s0 : 0<s := by unfold s; positivity
  have v0 : 0<v := matterVelocity_pos s (lowest S 0) s0 N0.1
  have r0 : 0<r := by change 0<actualMatterSlope S B 0; rw [R]; norm_num
  have v2 : v^2=1-4*lowest S 0/s :=
    Real.sq_sqrt (sub_nonneg.2 ((div_le_iff₀ s0).2 (by simpa using N0.1.le)))
  have kk : measuredCurvatureSum S 0 le_rfl<0 := by
    rw [K]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have Nrm := second_load_response_exact_normalization s M (lowest S 0) r
    (measuredCurvatureSum S 0 le_rfl) v N0.1 M0 r0 v0 v2 s0 kk
  have Norm : 1-(s-4*lowest S 0)*measuredCurvatureSum S 0 le_rfl/(2*r^2)=2 :=
    (actual_two_level_exact_normalized_curvature S m Δ D L U W).2.2
  have d0u := uniqueDiffWithinAt_Ici (0:ℝ)
  have pulseρ : P ρ = pulseAverage (fun u=>physicalCutProjector S B (lowest S 0+(s/4-lowest S 0)*u)/r) := by
    let q := physicalCutProjector S B
    have Pi : P ρ=(2/(s*v))*(∫ y in Ioo (lowest S 0) (s/4),q y/matterVelocity s y)/r := by
      unfold P
      rw [DP.1.derivWithin d0u]
      unfold windowTail
      rw [intervalIntegral.integral_of_le (by linarith [N0.1]),integral_Ioc_eq_integral_Ioo]
      change -16*Real.pi/(M*s*v)*((-(M/(8*Real.pi))*(∫ y in Ioo (lowest S 0) (s/4),q y/matterVelocity s y))/r) = _
      field_simp [M0.ne',s0.ne',v0.ne',r0.ne',Real.pi_ne_zero]
      ring
    rw [Pi,actual_mass_tail_to_pulse_average q s (lowest S 0) s0 N0.1]
    unfold pulseAverage
    simp_rw [←mul_div_assoc,integral_div,q]
  have pulseρ' : P ρ = pulseAverage (fun u=>physicalCutProjector S B (m+Δ*(u/4))/r) := by
    rw [pulseρ,F]
    have E (u : ℝ) : m+(s/4-m)*u=m+Δ*(u/4) := by unfold s; ring
    simp only [E]
  refine ⟨?_,?_,?_,?_⟩
  · unfold P
    rw [DC.1.derivWithin d0u,zero_div,mul_zero]
  · rw [pulseρ']
    exact actual_two_level_exact_normalized_pulse S m Δ D L U W
  · unfold P
    rw [DC.2.2.1.derivWithin d0u]
    change -16*Real.pi/(M*s*v)*(M*(-s*v/(16*Real.pi))*r/r)=1
    field_simp [M0.ne',s0.ne',v0.ne',r0.ne',Real.pi_ne_zero]
  · unfold T
    rw [DC.2.1.derivWithin d0u,DP.2.derivWithin d0u,DC.2.2.2.derivWithin d0u,mul_zero]
    have Eq : M/(8*Real.pi)*r^2/v=M*r^2/(8*Real.pi*v) := by
      field_simp [Real.pi_ne_zero,v0.ne']
    change (0,8*Real.pi*v/(M*r^2)*(M/(8*Real.pi)*r^2/v),_)=(0,1,2)
    rw [Eq,Nrm.1,Nrm.2.1,Norm]

#print axioms bare_two_level_window_persists
#print axioms original_two_level_bare_actual_pulse_and_012

#print axioms bare_chart_matter_hasDerivWithinAt
#print axioms original_pair_bare_right_scan_derivatives
#print axioms original_compliance_pole_bare_right_scan_derivatives
end
end SAQG.Full.Dynamics.Section31
