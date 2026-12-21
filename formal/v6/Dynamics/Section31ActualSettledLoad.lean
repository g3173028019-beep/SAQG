import Dynamics.Section31FiniteReadback
import Dynamics.Section31ScannedPairResponse
import Dynamics.Section31StationPoleTrace
import Dynamics.Section31ActualStationCompliance

/-! Original §31.5 lines 8594–8606: three actual settled load cuts,
with the exact triangular reference over one common strict frequency
window. The bare endpoint needs continuity, not an unphysical
two-sided load derivative. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart Section16PoleOnset
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

/-- The original triangular FTC remains valid with just continuity
at both ends, including the bare loaded endpoint. -/
theorem actual_secant_triangular_continuous_endpoints
    (f f₁ f₂ : ℝ→ℝ) (x₀ x₁ x₂ : ℝ) (A : x₀<x₁) (B : x₁<x₂)
    (C₀ : ContinuousOn f (Icc x₀ x₂)) (C₁ : ContinuousOn f₁ (Icc x₀ x₂))
    (C₂ : ContinuousOn f₂ (Icc x₀ x₂))
    (D₁ : ∀ t∈Ioo x₀ x₂,HasDerivAt f (f₁ t) t)
    (D₂ : ∀ t∈Ioo x₀ x₂,HasDerivAt f₁ (f₂ t) t) :
    secondSecant f x₀ x₁ x₂=triangularReadback f₂ x₀ x₁ x₂ := by
  let qL := fun t=>(t-x₀)*f₁ t-f t
  let qR := fun t=>(x₂-t)*f₁ t+f t
  have S₁ : Icc x₀ x₁⊆Icc x₀ x₂ := Icc_subset_Icc_right B.le
  have S₂ : Icc x₁ x₂⊆Icc x₀ x₂ := Icc_subset_Icc_left A.le
  have cL : ContinuousOn qL (Icc x₀ x₁) :=
    (((continuous_id.sub continuous_const).continuousOn).mul (C₁.mono S₁)).sub (C₀.mono S₁)
  have cR : ContinuousOn qR (Icc x₁ x₂) :=
    (((continuous_const.sub continuous_id).continuousOn).mul (C₁.mono S₂)).add (C₀.mono S₂)
  have dL (t : ℝ) (T : t∈Ioo x₀ x₁) : HasDerivAt qL ((t-x₀)*f₂ t) t := by
    have U : t∈Ioo x₀ x₂ := ⟨T.1,T.2.trans B⟩
    convert (((hasDerivAt_id t).sub_const x₀).mul (D₂ t U)).sub (D₁ t U) using 1
    · rfl
    · simp [id_eq]
  have dR (t : ℝ) (T : t∈Ioo x₁ x₂) : HasDerivAt qR ((x₂-t)*f₂ t) t := by
    have U : t∈Ioo x₀ x₂ := ⟨A.trans T.1,T.2⟩
    convert (((hasDerivAt_id t).const_sub x₂).mul (D₂ t U)).add (D₁ t U) using 1
    · rfl
    · simp [id_eq]
  have IL : IntervalIntegrable (fun t=>(t-x₀)*f₂ t) volume x₀ x₁ := ((continuous_id.sub continuous_const).continuousOn.mul
    (C₂.mono S₁)).intervalIntegrable_of_Icc A.le
  have IR : IntervalIntegrable (fun t=>(x₂-t)*f₂ t) volume x₁ x₂ := ((continuous_const.sub continuous_id).continuousOn.mul
    (C₂.mono S₂)).intervalIntegrable_of_Icc B.le
  have L := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le A.le cL dL IL
  have R := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le B.le cR dR IR
  have EL : (fun t=>((t-x₀)/(x₁-x₀))*f₂ t)=
      fun t=>(x₁-x₀)⁻¹*((t-x₀)*f₂ t) := by funext t; ring
  have ER : (fun t=>((x₂-t)/(x₂-x₁))*f₂ t)=
      fun t=>(x₂-x₁)⁻¹*((x₂-t)*f₂ t) := by funext t; ring
  unfold secondSecant triangularReadback
  rw [EL,ER,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,L,R]
  unfold qL qR
  field_simp [(sub_pos.2 A).ne',(sub_pos.2 B).ne']
  ring

private theorem triangular_difference (f g : ℝ→ℝ) (l t u : ℝ)
    (L : l<t) (U : t<u) (F : ContinuousOn f (Icc l u)) (G : ContinuousOn g (Icc l u)) :
    triangularReadback (fun x=>f x-g x) l t u =
      triangularReadback f l t u-triangularReadback g l t u := by
  unfold triangularReadback
  simp_rw [mul_sub]
  have cL : Continuous (fun x : ℝ=>(x-l)/(t-l)) := by fun_prop
  have cR : Continuous (fun x : ℝ=>(u-x)/(u-t)) := by fun_prop
  have FL : IntervalIntegrable (fun x=>((x-l)/(t-l))*f x) volume l t := (cL.continuousOn.mul
    (F.mono (Icc_subset_Icc_right U.le))).intervalIntegrable_of_Icc L.le
  have leftG : IntervalIntegrable (fun x=>((x-l)/(t-l))*g x) volume l t := (cL.continuousOn.mul
    (G.mono (Icc_subset_Icc_right U.le))).intervalIntegrable_of_Icc L.le
  have FR : IntervalIntegrable (fun x=>((u-x)/(u-t))*f x) volume t u := (cR.continuousOn.mul
    (F.mono (Icc_subset_Icc_left L.le))).intervalIntegrable_of_Icc U.le
  have GR : IntervalIntegrable (fun x=>((u-x)/(u-t))*g x) volume t u := (cR.continuousOn.mul
    (G.mono (Icc_subset_Icc_left L.le))).intervalIntegrable_of_Icc U.le
  rw [intervalIntegral.integral_sub FL leftG,intervalIntegral.integral_sub FR GR]
  ring

private theorem tail_continuous_on {g : ℝ→ℝ} {a s : ℝ} (L : a≤s/4)
    (I : IntervalIntegrable g volume a (s/4)) :
    ContinuousOn (windowTail g s) (Icc a (s/4)) := by
  have K : IntegrableOn g (uIcc a (s/4)) volume := by
    rw [uIcc_of_le L]
    exact I.1.congr_set_ae Ioc_ae_eq_Icc.symm
  change ContinuousOn (fun y=>∫ t in y..s/4,g t) (Icc a (s/4))
  simpa only [uIcc_of_le L] using intervalIntegral.continuousOn_primitive_interval_left K

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
/-- The continuous chart coefficient is used at the bare endpoint too;
the true ordinary derivatives are taken only at positive interior loads. -/
private theorem settled_chart_curvature_continuousAt (S : SpectralPort ι) (j : ι) (y : ℝ)
    (H : ∀ i,i≠j → 0<baseGap S i-y) (D : chartDen S j y≠0) :
    ContinuousAt (chartCurvature S j) y := by
  let d := fun z : ℝ=>z-baseGap S j
  let n := fun z : ℝ=>S.w j+(d z)^2*regularSlope S j z
  have Cd : ContinuousAt d y := continuousAt_id.sub continuousAt_const
  have Cs := (chart_aux_first_hasDerivAt S j y H).continuousAt
  have Ct := (chart_aux_second_hasDerivAt S j y H).continuousAt
  have Ctt : ContinuousAt (chartRegularSecond S j) y := by
    unfold chartRegularSecond ContinuousAt
    apply tendsto_finsetSum
    intro i I
    have Z : baseGap S i-y≠0 := (H i (Finset.mem_erase.mp I).1).ne'
    have E : ContinuousAt (fun z : ℝ=>(2*S.w i)/(baseGap S i-z)^3) y :=
      continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 3) (pow_ne_zero 3 Z)
    exact E.tendsto
  have Cn : ContinuousAt n y := continuousAt_const.add ((Cd.pow 2).mul Ct)
  have Cden : ContinuousAt (chartDen S j) y := continuousAt_const.sub (Cd.mul Cs)
  exact ((((Cd.const_mul 2).mul Ct).add ((Cd.pow 2).mul Ctt)).div
    (Cden.pow 2) (pow_ne_zero 2 D)).add
    (((Cn.const_mul 2).mul (Cs.add (Cd.mul Ct))).div
      (Cden.pow 3) (pow_ne_zero 3 D))

private theorem settled_chart_integrands_continuous
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M s l u : ℝ)
    (L : 0≤l) (hs : 0<s) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (W : ∀ t∈Icc l u,4*lowest S t<s) :
    ContinuousOn (actualMatterSlope S B) (Icc l u) ∧
    ContinuousOn (stationPairCoefficient S B M s) (Icc l u) ∧
    ContinuousOn (stationPoleCoefficient S B M s) (Icc l u) := by
  have Cm : ContinuousOn (lowest S) (Icc l u) :=
    (lowest_lip_domain S).continuousOn.mono (fun _ T=>L.trans T.1)
  have Cr : ContinuousOn (actualMatterSlope S B) (Icc l u) := by
    intro t T
    obtain ⟨H,_,D,Q,_⟩ := actual_first_chart_data S B t (L.trans T.1) hv hd
    have V := ((chart_slope_hasDerivAt S B.first (lowest S t) H D.ne').continuousAt).inv₀ Q.ne'
    exact V.comp_continuousWithinAt (Cm t T)
  have Cq : ContinuousOn (stationChartCurvatureAt S B) (Icc l u) := by
    have H : ContinuousOn (fun t=>chartCurvature S B.first (lowest S t)) (Icc l u) := by
      intro t T
      obtain ⟨H,_,D,_,_⟩ := actual_first_chart_data S B t (L.trans T.1) hv hd
      have V := settled_chart_curvature_continuousAt S B.first (lowest S t) H D.ne'
      exact V.comp_continuousWithinAt (Cm t T)
    exact H.neg.mul (Cr.pow 3)
  have Cv : ContinuousOn (fun t=>matterVelocity s (lowest S t)) (Icc l u) :=
    (show Continuous (matterVelocity s) by unfold matterVelocity; fun_prop).comp_continuousOn Cm
  have CP : ContinuousOn (stationPairCoefficient S B M s) (Icc l u) := by
    unfold stationPairCoefficient
    exact ((Cr.pow 2).const_mul M).div (Cv.const_mul (8*Real.pi)) (fun t T=>
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (matterVelocity_pos s (lowest S t) hs (W t T)).ne')
  refine ⟨Cr,CP,?_⟩
  unfold stationPoleCoefficient
  exact CP.sub (((Cv.const_mul (M*s)).div_const (16*Real.pi)).mul Cq)

/-- Three actual cuts on one closed load range. `N` is literally
the triangular integral of M r(t)^2/(8π v(t)), not an abstract
normalization. Both endpoints may be used in the measured secants. -/
theorem original_actual_three_settled_load_secants
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M a b δ s x₀ x₁ x₂ : ℝ)
    (hM : 0<M) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (gap : ∀ i,δ≤S.mass i^2) (x₀pos : 0≤x₀) (L : x₀<x₁) (U : x₁<x₂)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W : ∀ t∈Icc x₀ x₂,∃ ht : 0≤t,
      s∈Ioo (4*lowest S t) (firstWindowUpper S B t a b ht)) :
    let ρν := fun t=>M/(8*Real.pi)*stationActualComplianceCut S t s δ hδ gap a b
    let ρpair := fun t=>actualHeldPairDensity S M t a b s
    let ρpole := fun t=>if ht : 0≤t then poleTraceDensity S M t a b ht ha.le hb.le s else 0
    let N := triangularReadback (stationPairCoefficient S B M s) x₀ x₁ x₂
    0<N ∧
    secondSecant ρν x₀ x₁ x₂=0 ∧
    secondSecant ρpair x₀ x₁ x₂=N ∧
    secondSecant ρpole x₀ x₁ x₂=triangularReadback (stationPoleCoefficient S B M s) x₀ x₁ x₂ ∧
    secondSecant ρν x₀ x₁ x₂/N=0 ∧
    secondSecant ρpair x₀ x₁ x₂/N=1 ∧
    1<secondSecant ρpole x₀ x₁ x₂/N := by
  intro ρν ρpair ρpole N
  let J := Icc x₀ x₂
  let m := lowest S
  let g := physicalTailAmplitude S B s
  let cInv := physicalLoadInverse S B
  let pairFirst := fun t=>-(M/(8*Real.pi))*windowTail g s (m t)
  let poleFirst := fun t=>M*((-s*matterVelocity s (m t)/(16*Real.pi))*actualMatterSlope S B t)
  have tpos (t : ℝ) (T : t∈J) : 0≤t := x₀pos.trans T.1
  have window (t : ℝ) (T : t∈J) : s∈Ioo (4*lowest S t) (firstWindowUpper S B t a b (tpos t T)) :=
    (W t T).choose_spec
  have in0 : x₀∈J := ⟨le_rfl,(L.trans U).le⟩
  have in1 : x₁∈J := ⟨L.le,U.le⟩
  have in2 : x₂∈J := ⟨(L.trans U).le,le_rfl⟩
  have hs : 0<s := by
    have h := (window x₀ in0).1
    have hm : 0<lowest S x₀ := by rw [lowest_eq S x₀ x₀pos]; exact (loadedPort S x₀ x₀pos).positive _
    linarith
  have mEdge (t : ℝ) (T : t∈J) : 4*m t<s := (window t T).1
  obtain ⟨Cr,CP,CE⟩ := settled_chart_integrands_continuous S B M s x₀ x₂
    x₀pos hs hv hDist mEdge
  have Cm : ContinuousOn m J :=
    (lowest_lip_domain S).continuousOn.mono (fun t T=>tpos t T)
  let y₀ := m x₀
  let z := s/4
  let d := min a b
  have yz : y₀≤z := by unfold y₀ z; linarith [(window x₀ in0).1]
  have dy : 0<d := lt_min ha hb
  have upper0 : z≤m (x₀+d) := by
    have T := ((window x₀ in0).2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    unfold m d z
    linarith only [T]
  have Y (t : ℝ) (T : t∈J) : m t∈Icc y₀ z :=
    ⟨lowest_monotone S x₀pos T.1,by unfold z; linarith only [mEdge t T]⟩
  have charts (y : ℝ) (Y : y∈Icc y₀ z) :
      ContinuousAt cInv y ∧ ContinuousAt (physicalCutProjector S B) y := by
    obtain ⟨t,T,E⟩ := intermediate_value_Icc (show x₀≤x₀+d by linarith only [dy])
      ((lowest_lip_domain S).continuousOn.mono (fun _ T=>x₀pos.trans T.1))
      (show y∈Icc (lowest S x₀) (lowest S (x₀+d)) from ⟨Y.1,Y.2.trans upper0⟩)
    obtain ⟨H,_,D,Q,_⟩ := actual_first_chart_data S B t (x₀pos.trans T.1) hv hDist
    rw [←E]
    exact ⟨(load_chart_hasDerivAt S B.first (lowest S t) H D.ne').continuousAt,
      ((chart_slope_hasDerivAt S B.first (lowest S t) H D.ne').continuousAt).inv₀ Q.ne'⟩
  have I : IntervalIntegrable g volume y₀ z :=
    matter_velocity_weight_integrable _ s y₀ hs (mEdge x₀ in0)
      (fun y T=>(charts y T).2.continuousWithinAt)
  have K : IntervalIntegrable (fun y=>cInv y*g y) volume y₀ z := by
    have CI : ContinuousOn (fun y=>cInv y*physicalCutProjector S B y) (Icc y₀ z) :=
      fun y T=>((charts y T).1.mul (charts y T).2).continuousWithinAt
    convert matter_velocity_weight_integrable _ s y₀ hs (mEdge x₀ in0) CI using 1
    funext y
    unfold g physicalTailAmplitude
    ring
  have Ig (t : ℝ) (T : t∈J) : IntervalIntegrable g volume (m t) z := by
    apply I.mono_set
    rw [uIcc_of_le (Y t T).2,uIcc_of_le yz]
    exact Icc_subset_Icc_left (Y t T).1
  have Kg (t : ℝ) (T : t∈J) : IntervalIntegrable (fun y=>cInv y*g y) volume (m t) z := by
    apply K.mono_set
    rw [uIcc_of_le (Y t T).2,uIcc_of_le yz]
    exact Icc_subset_Icc_left (Y t T).1
  have gMeas : Measurable g := by
    unfold g physicalTailAmplitude physicalCutProjector chartSlope chartDen regularSum regularSlope matterVelocity
    fun_prop
  have Ct := (tail_continuous_on yz I).comp Cm Y
  have Ck := (tail_continuous_on yz K).comp Cm Y
  have Eρ : EqOn ρpair (pairWindowAtLoad s M cInv g m) J := by
    intro t T
    have E := original_pair_cut_in_squared_mass_coordinate S B M t a b δ s hM
      (tpos t T) ha hb hδ gap hv hDist (window t T)
    change ρpair t=physicalPairLiteral S B M t s at E
    rw [E,pair_window_difference_of_primitives_is_literal s M cInv g m t (Ig t T) (Kg t T)]
    unfold physicalPairLiteral
    rw [intervalIntegral.integral_of_le (Y t T).2,integral_Ioc_eq_integral_Ioo]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    unfold cInv g physicalTailAmplitude
    ring
  have Cpair : ContinuousOn ρpair J :=
    ((Ck.sub (continuous_id.continuousOn.mul Ct)).const_mul (M/(8*Real.pi))).congr Eρ
  have CpairFirst : ContinuousOn pairFirst J := Ct.const_mul _
  have Dpair (t : ℝ) (T : t∈Ioo x₀ x₂) :
      HasDerivAt ρpair (pairFirst t) t := by
    have T' := Ioo_subset_Icc_self T
    have Tv : 0<t := x₀pos.trans_lt T.1
    have N : ∀ᶠ q in 𝓝 t,firstWindowScanOpen S B a b s q := by
      filter_upwards [Ioo_mem_nhds T.1 T.2] with q Q
      exact ⟨x₀pos.trans_lt Q.1,window q (Ioo_subset_Icc_self Q)⟩
    exact (actual_held_pair_scan_derivatives S B M t a b δ s hM Tv ha hb hδ gap hv hDist
      (window t T') N).1
  have DpairFirst (t : ℝ) (T : t∈Ioo x₀ x₂) :
      HasDerivAt pairFirst (stationPairCoefficient S B M s t) t := by
    have T' := Ioo_subset_Icc_self T
    have cg : ContinuousAt g (m t) := (charts (m t) (Y t T')).2.div
      ((show Continuous (matterVelocity s) by unfold matterVelocity; fun_prop).continuousAt)
      (matterVelocity_pos s (m t) hs (mEdge t T')).ne'
    have dd : HasDerivAt (windowTail g s) (-g (m t)) (m t) :=
      intervalIntegral.integral_hasDerivAt_left (Ig t T')
        gMeas.stronglyMeasurable.stronglyMeasurableAtFilter cg
    have md := actual_matter_hasDerivAt S B t (x₀pos.trans_lt T.1) hv hDist
    have E := ((dd.comp t md).const_mul (-(M/(8*Real.pi))))
    convert E using 1
    · rfl
    · have eg : g (m t)=actualMatterSlope S B t/matterVelocity s (m t) := rfl
      rw [eg]
      unfold stationPairCoefficient
      ring
  have finitePair := actual_secant_triangular_continuous_endpoints ρpair pairFirst
    (stationPairCoefficient S B M s) x₀ x₁ x₂ L U Cpair CpairFirst CP Dpair DpairFirst
  have Cpole : ContinuousOn (fun t=>M*phi s (m t)) J := by
    intro t T
    have V := (bright_pole_strict_mass_derivatives s (m t) hs (mEdge t T)).1.continuousAt
    exact (V.comp_continuousWithinAt (Cm t T)).const_mul M
  have Cvel : Continuous (matterVelocity s) := by unfold matterVelocity; fun_prop
  have CpoleFirst : ContinuousOn poleFirst J :=
    (((((Cvel.comp_continuousOn Cm).const_mul (-s)).div_const (16*Real.pi)).mul Cr)).const_mul M
  have Dpole (t : ℝ) (T : t∈Ioo x₀ x₂) :
      HasDerivAt (fun t=>M*phi s (m t)) (poleFirst t) t ∧
        HasDerivAt poleFirst (stationPoleCoefficient S B M s t) t :=
    original_station_pole_derivatives S B M s t hs (x₀pos.trans_lt T.1)
      (mEdge t (Ioo_subset_Icc_self T)) hv hDist
  have finitePole := actual_secant_triangular_continuous_endpoints (fun t=>M*phi s (m t))
    poleFirst (stationPoleCoefficient S B M s) x₀ x₁ x₂ L U Cpole CpoleFirst CE
    (fun t T=>(Dpole t T).1) (fun t T=>(Dpole t T).2)
  have Edges (t : ℝ) (T : t∈J) : ρν t=0 ∧ ρpole t=M*phi s (m t) := by
    obtain ⟨V,H⟩ := actual_compliance_dark_poles_bright_in_window S B M t a b δ s
      (tpos t T) ha hb hδ gap (window t T)
    refine ⟨?_,?_⟩
    · change M/(8*Real.pi)*stationActualComplianceCut S t s δ hδ gap a b=0
      change stationActualComplianceCut S t s δ hδ gap a b=0 at V
      rw [V,mul_zero]
    · change (if ht : 0≤t then poleTraceDensity S M t a b ht ha.le hb.le s else 0)=_
      rw [dite_eq_left (tpos t T)]
      exact H
  have Eν : secondSecant ρν x₀ x₁ x₂=0 := by
    simp only [secondSecant,(Edges x₀ in0).1,(Edges x₁ in1).1,(Edges x₂ in2).1,sub_self,zero_div]
  have Eπ : secondSecant ρpole x₀ x₁ x₂=
      triangularReadback (stationPoleCoefficient S B M s) x₀ x₁ x₂ := by
    unfold secondSecant at finitePole ⊢
    rw [(Edges x₀ in0).2,(Edges x₁ in1).2,(Edges x₂ in2).2]
    exact finitePole
  have strict (t : ℝ) (T : t∈Ioo x₀ x₂) :=
    original_station_pole_coefficient_strict S B M s t hM hs (x₀pos.trans T.1.le)
      (mEdge t (Ioo_subset_Icc_self T)) hv hDist
  have pN : 0<N := triangular_strict_positive _ x₀ x₁ x₂ L U CP (fun t T=>(strict t T).1)
  have H := triangular_strict_positive _ x₀ x₁ x₂ L U (CE.sub CP)
    (fun t T=>sub_pos.2 (strict t T).2)
  have diff := triangular_difference (stationPoleCoefficient S B M s)
    (stationPairCoefficient S B M s) x₀ x₁ x₂ L U CE CP
  change 0<triangularReadback (fun t=>stationPoleCoefficient S B M s t-
    stationPairCoefficient S B M s t) x₀ x₁ x₂ at H
  rw [diff,←Eπ] at H
  exact ⟨pN,Eν,finitePair,Eπ,by rw [Eν,zero_div],by rw [finitePair,div_self pN.ne'],
    (lt_div_iff₀ pN).2 (by simpa only [one_mul] using sub_pos.1 H)⟩

#print axioms actual_secant_triangular_continuous_endpoints
#print axioms original_actual_three_settled_load_secants
end
end SAQG.Full.Dynamics.Section31
