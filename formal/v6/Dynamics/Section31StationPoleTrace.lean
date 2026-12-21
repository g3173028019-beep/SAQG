import Dynamics.Section31StationPairIntegral
import Dynamics.Section31StationFTC
import Dynamics.Section31MatterCurvature
import Dynamics.Section31LoadReadback

/-! Original shifted-pole station experiment. Four actual mixed traces
cancel their one-station terms before any restriction of channels.
The surviving rectangle density is the actual second derivative of
the same bright pole, with the measured concave load chart. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart SAQG.Release.MeasuredFirstBranch Section16PoleOnset
open Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1250000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def stationActualPoleCut (S : SpectralPort ι) (M x s : ℝ) (hx : 0≤x) (a b : ℝ) : ℝ :=
  if A : 0≤a then
    if B₀ : 0≤b then poleTraceDensity S M x a b hx A B₀ s else 0
  else 0

def stationPoleTraceAt (S : SpectralPort ι) (s c : ℝ) : ℝ :=
  if H : 0≤c then traceWeight S c H s else 0

def stationChartCurvatureAt (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ) : ℝ :=
  -chartCurvature S B.first (lowest S c)*(actualMatterSlope S B c)^3

def stationPairCoefficient (S : SpectralPort ι) (B : BaseFirstTwo S) (M s c : ℝ) : ℝ :=
  M*(actualMatterSlope S B c)^2/(8*Real.pi*matterVelocity s (lowest S c))

def stationPoleCoefficient (S : SpectralPort ι) (B : BaseFirstTwo S) (M s c : ℝ) : ℝ :=
  stationPairCoefficient S B M s c-
    (M*s*matterVelocity s (lowest S c)/(16*Real.pi))*stationChartCurvatureAt S B c

private def polePrimitive (S : SpectralPort ι) (M s c : ℝ) : ℝ := M*phi s (lowest S c)

private def polePrimitiveFirst (S : SpectralPort ι) (B : BaseFirstTwo S) (M s c : ℝ) : ℝ :=
  M*((-s*matterVelocity s (lowest S c)/(16*Real.pi))*actualMatterSlope S B c)

private theorem station_pair_edge_le_heavy (m v : ℝ) (H : m≤v) (V : 0≤v) :
    (Real.sqrt m+Real.sqrt v)^2≤4*v := by
  have T := Real.sqrt_le_sqrt H
  have Q : Real.sqrt m+Real.sqrt v≤Real.sqrt v+Real.sqrt v := by linarith
  calc
    _≤(Real.sqrt v+Real.sqrt v)^2 := pow_le_pow_left₀ (by positivity) Q 2
    _=_ := by nlinarith only [Real.sq_sqrt V]

private theorem actual_trace_on_station_window (S : SpectralPort ι) (B : BaseFirstTwo S)
    (s c : ℝ) (hs : 0<s) (hc : 0≤c)
    (U : s<(Real.sqrt (lowest S c)+Real.sqrt ((loadedPort S c hc).mass (secondIndex S B c hc)))^2) :
    stationPoleTraceAt S s c=phi s (lowest S c) := by
  let P := loadedPort S c hc
  let k := firstIndex S c hc
  let j := secondIndex S B c hc
  have hP : lowest S c≤P.mass j := (lowest_eq S c hc).le.trans (firstIndex_min S c hc j)
  have E : (Real.sqrt (lowest S c)+Real.sqrt (P.mass j))^2≤4*P.mass j :=
    station_pair_edge_le_heavy _ _ hP (P.positive j).le
  unfold stationPoleTraceAt
  rw [dite_eq_left hc]
  unfold traceWeight
  rw [Finset.sum_eq_single k,←lowest_eq S c hc]
  · intro i _ I
    apply phi_zero _ _ hs
    exact (U.le.trans E).trans
      (mul_le_mul_of_nonneg_left ((secondIndex_spec S B c hc).2 i I) (by norm_num))
  · simp

omit [Nonempty ι] in
private theorem station_pole_cut_as_mixed_trace (S : SpectralPort ι) (M x s : ℝ) (hx : 0≤x)
    (a b : ℝ) (A : 0≤a) (B₀ : 0≤b) :
    stationActualPoleCut S M x s hx a b=
      M*(stationPoleTraceAt S s (x+a+b)+stationPoleTraceAt S s x-
        stationPoleTraceAt S s (x+a)-stationPoleTraceAt S s (x+b)) := by
  unfold stationActualPoleCut stationPoleTraceAt
  rw [dite_eq_left A,dite_eq_left B₀,dite_eq_left (by positivity : 0≤x+a+b),
    dite_eq_left hx,dite_eq_left (by positivity : 0≤x+a),dite_eq_left (by positivity : 0≤x+b)]
  rfl

private theorem station_sum_covers_closed_rectangle (x a₀ a₁ b₀ b₁ c : ℝ)
    (C : c∈Icc (x+a₀+b₀) (x+a₁+b₁)) (A : a₀≤a₁) (B : b₀≤b₁) :
    ∃ q : ℝ×ℝ, q∈Icc a₀ a₁ ×ˢ Icc b₀ b₁ ∧ c=x+q.1+q.2 := by
  by_cases E : c-x-b₀≤a₁
  · exact ⟨(c-x-b₀,b₀),⟨⟨by linarith [C.1],E⟩,⟨le_rfl,B⟩⟩,by change c=x+(c-x-b₀)+b₀; ring⟩
  · exact ⟨(a₁,c-x-a₁),⟨⟨A,le_rfl⟩,⟨by linarith [lt_of_not_ge E],by linarith [C.2]⟩⟩,
      by change c=x+a₁+(c-x-a₁); ring⟩

omit [Nonempty ι] in
private theorem chart_curvature_continuous_at (S : SpectralPort ι) (j : ι) (y : ℝ)
    (H : ∀ i,i≠j → 0<baseGap S i-y) (D : chartDen S j y≠0) :
    ContinuousAt (chartCurvature S j) y := by
  let d := fun z : ℝ=>z-baseGap S j
  let n := fun z : ℝ=>S.w j+(d z)^2*regularSlope S j z
  have Cd : ContinuousAt d y := continuousAt_id.sub continuousAt_const
  have Cs := (chart_aux_first_hasDerivAt S j y H).continuousAt
  have Ct := (chart_aux_second_hasDerivAt S j y H).continuousAt
  have Ctt : ContinuousAt (chartRegularSecond S j) y := by
    unfold chartRegularSecond
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro i I
    have Z : baseGap S i-y≠0 := (H i (Finset.mem_erase.mp I).1).ne'
    have A : ContinuousAt (fun z : ℝ=>baseGap S i-z) y := continuousAt_const.sub continuousAt_id
    have E : ContinuousAt (fun z : ℝ=>(2*S.w i)/(baseGap S i-z)^3) y :=
      continuousAt_const.div (A.pow 3) (pow_ne_zero 3 Z)
    exact E.tendsto
  have Cn : ContinuousAt n y := continuousAt_const.add ((Cd.pow 2).mul Ct)
  have Cden : ContinuousAt (chartDen S j) y := continuousAt_const.sub (Cd.mul Cs)
  have C₁ := (((Cd.const_mul 2).mul Ct).add ((Cd.pow 2).mul Ctt)).div
    (Cden.pow 2) (pow_ne_zero 2 D)
  have C₂ := ((Cn.const_mul 2).mul (Cs.add (Cd.mul Ct))).div
    (Cden.pow 3) (pow_ne_zero 3 D)
  exact C₁.add C₂

private theorem pole_continuities (S : SpectralPort ι) (B : BaseFirstTwo S) (M s l u : ℝ)
    (s0 : 0<s) (l0 : 0≤l) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W : ∀ c∈Icc l u,4*lowest S c<s) :
    ContinuousOn (polePrimitive S M s) (Icc l u) ∧
    ContinuousOn (polePrimitiveFirst S B M s) (Icc l u) ∧
    ContinuousOn (stationPoleCoefficient S B M s) (Icc l u) := by
  let I := Icc l u
  have Cm : ContinuousOn (lowest S) I :=
    (lowest_lip_domain S).continuousOn.mono (fun c C=>l0.trans C.1)
  have Cr : ContinuousOn (actualMatterSlope S B) I := by
    intro c C
    obtain ⟨H,_,D,Q,_⟩ := actual_first_chart_data S B c (l0.trans C.1) hv hDist
    have V := ((chart_slope_hasDerivAt S B.first (lowest S c) H D.ne').continuousAt).inv₀ Q.ne'
    exact V.comp_continuousWithinAt (Cm c C)
  have Cφ : ContinuousOn (polePrimitive S M s) I := by
    intro c C
    have V := ((bright_pole_strict_mass_derivatives s (lowest S c) s0 (W c C)).1.continuousAt)
    exact (V.comp_continuousWithinAt (Cm c C)).const_mul M
  have Cq : ContinuousOn (stationChartCurvatureAt S B) I := by
    have CH : ContinuousOn (fun c=>chartCurvature S B.first (lowest S c)) I := by
      intro c C
      obtain ⟨H,_,D,_,_⟩ := actual_first_chart_data S B c (l0.trans C.1) hv hDist
      exact (chart_curvature_continuous_at S B.first (lowest S c) H D.ne').comp_continuousWithinAt (Cm c C)
    exact CH.neg.mul (Cr.pow 3)
  have Cv : ContinuousOn (fun c=>matterVelocity s (lowest S c)) I :=
    (show Continuous (matterVelocity s) by unfold matterVelocity; fun_prop).comp_continuousOn Cm
  have Cv₀ (c : ℝ) (C : c∈I) : matterVelocity s (lowest S c)≠0 :=
    (matterVelocity_pos s (lowest S c) s0 (W c C)).ne'
  have CP : ContinuousOn (stationPairCoefficient S B M s) I := by
    unfold stationPairCoefficient
    exact ((Cr.pow 2).const_mul M).div (Cv.const_mul (8*Real.pi))
      (fun c C=>mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Cv₀ c C))
  refine ⟨Cφ,?_,?_⟩
  · unfold polePrimitiveFirst
    exact (((Cv.const_mul (-s)).div_const (16*Real.pi)).mul Cr).const_mul M
  · unfold stationPoleCoefficient
    exact CP.sub (((Cv.const_mul (M*s)).div_const (16*Real.pi)).mul Cq)

/-- On a physically allowed strict first window, the ordinary pole
second derivative uses the true rank-one load curvature. -/
theorem original_station_pole_derivatives (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M s c : ℝ) (s0 : 0<s) (c0 : 0<c) (W : 4*lowest S c<s)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    HasDerivAt (polePrimitive S M s) (polePrimitiveFirst S B M s c) c ∧
    HasDerivAt (polePrimitiveFirst S B M s) (stationPoleCoefficient S B M s c) c := by
  obtain ⟨P,Q⟩ := bright_pole_strict_mass_derivatives s (lowest S c) s0 W
  have Dc := actual_matter_hasDerivAt S B c c0 hv hDist
  have Dr := (actual_rank_one_matter_curvature S B c c0 hv hDist).2.1
  refine ⟨(P.comp c Dc).const_mul M,?_⟩
  have H := (((Q.comp c Dc).mul Dr).const_mul M)
  convert H using 1
  · rfl
  · unfold stationPoleCoefficient stationPairCoefficient stationChartCurvatureAt
    simp only [Function.comp_apply]
    ring

theorem original_four_station_cut_pole_integral
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x s M a₀ a₁ b₀ b₁ : ℝ)
    (hx : 0≤x) (hs : 0<s) (A₀ : 0≤a₀) (B₀ : 0≤b₀) (A : a₀<a₁) (L : b₀<b₁)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W : ∀ q∈Icc a₀ a₁ ×ˢ Icc b₀ b₁,actualStationFirstWindow S B x s q) :
    let f := fun q : ℝ×ℝ=>stationPoleCoefficient S B M s (x+q.1+q.2)
    IntegrableOn f (isolatedStationArea a₀ a₁ b₀ b₁) (volume.prod volume) ∧
      stationDifference (stationActualPoleCut S M x s hx) a₀ a₁ b₀ b₁=
        ∫ q in isolatedStationArea a₀ a₁ b₀ b₁,f q ∂(volume.prod volume) := by
  intro f
  let l := x+a₀+b₀
  let u := x+a₁+b₁
  have l0 : 0≤l := by unfold l; positivity
  have W₀ (c : ℝ) (C : c∈Icc l u) : 4*lowest S c<s := by
    obtain ⟨q,Q,E⟩ := station_sum_covers_closed_rectangle x a₀ a₁ b₀ b₁ c C A.le L.le
    rw [E]
    exact (W q Q).choose_spec.1
  obtain ⟨H₀,H₁,H₂⟩ := pole_continuities S B M s l u hs l0 hv hDist W₀
  have P (c : ℝ) (C : c∈Ioo l u) :=
    original_station_pole_derivatives S B M s c hs (l0.trans_lt C.1) (W₀ c (Ioo_subset_Icc_self C)) hv hDist
  have Ft := original_station_double_primitive x a₀ a₁ b₀ b₁ A L
    (polePrimitive S M s) (polePrimitiveFirst S B M s) (stationPoleCoefficient S B M s)
    H₀ H₁ H₂ (fun c C=>(P c C).1) (fun c C=>(P c C).2)
  have At (a b : ℝ) (A : a∈Icc a₀ a₁) (B₀ : b∈Icc b₀ b₁) :
      stationPoleTraceAt S s (x+a+b)=phi s (lowest S (x+a+b)) := by
    obtain ⟨hc,_,hi⟩ := W (a,b) ⟨A,B₀⟩
    exact actual_trace_on_station_window S B s (x+a+b) hs hc (hi.trans_le (min_le_right _ _))
  have A0' : a₀∈Icc a₀ a₁ := ⟨le_rfl,A.le⟩
  have A1' : a₁∈Icc a₀ a₁ := ⟨A.le,le_rfl⟩
  have B0' : b₀∈Icc b₀ b₁ := ⟨le_rfl,L.le⟩
  have B1' : b₁∈Icc b₀ b₁ := ⟨L.le,le_rfl⟩
  have A₁ : 0≤a₁ := A₀.trans A.le
  have B₁ : 0≤b₁ := B₀.trans L.le
  have C : ContinuousOn f (Icc a₀ a₁ ×ˢ Icc b₀ b₁) := by
    apply H₂.comp (show Continuous (fun q : ℝ×ℝ=>x+q.1+q.2) by fun_prop).continuousOn
    intro q Q
    exact ⟨by unfold l; linarith [Q.1.1,Q.2.1],by unfold u; linarith [Q.1.2,Q.2.2]⟩
  refine ⟨(C.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self),?_⟩
  rw [Ft]
  unfold stationDifference
  rw [station_pole_cut_as_mixed_trace S M x s hx a₁ b₁ A₁ B₁,
    station_pole_cut_as_mixed_trace S M x s hx a₀ b₀ A₀ B₀,
    station_pole_cut_as_mixed_trace S M x s hx a₁ b₀ A₁ B₀,
    station_pole_cut_as_mixed_trace S M x s hx a₀ b₁ A₀ B₁,
    At a₁ b₁ A1' B1',At a₀ b₀ A0' B0',At a₁ b₀ A1' B0',At a₀ b₁ A0' B1']
  unfold polePrimitive
  ring

theorem original_station_pole_coefficient_strict (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M s c : ℝ) (M0 : 0<M) (s0 : 0<s) (c0 : 0≤c) (W : 4*lowest S c<s)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    0<stationPairCoefficient S B M s c ∧
      stationPairCoefficient S B M s c<stationPoleCoefficient S B M s c := by
  have Q := actual_first_chart_data S B c c0 hv hDist
  have R : 0<actualMatterSlope S B c := inv_pos.2 Q.2.2.2.1
  have C : 0<chartCurvature S B.first (lowest S c) := Q.2.2.2.2
  have V := matterVelocity_pos s (lowest S c) s0 W
  have V₁ : 0<M*s*matterVelocity s (lowest S c)/(16*Real.pi) := by positivity
  have V₂ : stationChartCurvatureAt S B c<0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.2 C) (pow_pos R 3)
  refine ⟨by unfold stationPairCoefficient; positivity,?_⟩
  unfold stationPoleCoefficient
  linarith [mul_neg_of_pos_of_neg V₁ V₂]

#print axioms original_station_pole_derivatives
#print axioms original_four_station_cut_pole_integral
#print axioms original_station_pole_coefficient_strict
end
end SAQG.Full.Dynamics.Section31
