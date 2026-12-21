import Dynamics.Section31PhysicalAbelCoordinate

/-! Original actual first-band readback while the same matter load is
scanned. Coefficients are derived from the measured clamped lower lip,
not from a prepared gain or an instantaneous-pressure-to-load law. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart
open Set Filter MeasureTheory Function Section16PoleOnset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def actualHeldPairDensity (S : SpectralPort ι) (M x a b s : ℝ) : ℝ :=
  -2*(pairLipValue (clampedRepresentative S x a b) M s ((s-4*lowest S x)/2)).im

def firstWindowScanOpen (S : SpectralPort ι) (B : BaseFirstTwo S) (a b s x : ℝ) : Prop :=
  ∃ H : 0<x, s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b H.le)

def physicalTailAmplitude (S : SpectralPort ι) (B : BaseFirstTwo S) (s y : ℝ) :=
  physicalCutProjector S B y/matterVelocity s y

private theorem on_actual_chart_range_continuity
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

private theorem local_tail_and_chart_facts
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x a b s : ℝ)
    (X : 0<x) (A : 0<a) (B₀ : 0<b)
    (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le))
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    let y := lowest S x
    let g := physicalTailAmplitude S B s
    0<s ∧ ContinuousAt (physicalLoadInverse S B) y ∧ ContinuousAt g y ∧
      IntervalIntegrable g volume y (s/4) ∧
      IntervalIntegrable (fun v=>physicalLoadInverse S B v*g v) volume y (s/4) := by
  intro y g
  have M0 : 0<y := by
    unfold y
    rw [lowest_eq S x X.le]
    exact (loadedPort S x X.le).positive _
  have S0 : 0<s := by linarith [W.1]
  let d := min a b
  have dd : 0<d := lt_min A B₀
  have Y : s/4≤lowest S (x+d) := by
    have U := (W.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    unfold d
    linarith
  have C (u : ℝ) (U : u∈Icc y (s/4)) :=
    on_actual_chart_range_continuity S B x d u X.le dd.le ⟨U.1,U.2.trans Y⟩ hv hDist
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

/-- On any common open measurement scan the actual pointwise pair cut
has both printed load derivatives. This theorem retains the source's
same-body, same invariant and same frequency-assignment restriction. -/
theorem actual_held_pair_scan_derivatives
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s : ℝ) (M0 : 0<M) (X : 0<x) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le))
    (N : ∀ᶠ t in 𝓝 x, firstWindowScanOpen S B a b s t) :
    let m := lowest S x
    let r := actualMatterSlope S B x
    let g := physicalTailAmplitude S B s
    let ρ := fun t=>actualHeldPairDensity S M t a b s
    HasDerivAt ρ (-(M/(8*Real.pi))*windowTail g s m) x ∧
    HasDerivAt (fun t=>deriv ρ t) (M/(8*Real.pi)*r^2/matterVelocity s m) x := by
  intro m r g ρ
  let C := physicalLoadInverse S B
  let f := pairWindowAtLoad s M C g (lowest S)
  have HC : Measurable C := by
    unfold C physicalLoadInverse loadChart chartDen regularSum
    fun_prop
  have HG : Measurable g := by
    unfold g physicalTailAmplitude physicalCutProjector chartSlope chartDen regularSum regularSlope matterVelocity
    fun_prop
  have EQ : ρ =ᶠ[𝓝 x] f := by
    filter_upwards [N] with t T
    obtain ⟨Tx,Tw⟩ := T
    obtain ⟨_,_,_,I,J⟩ := local_tail_and_chart_facts S B t a b s Tx A B₀ Tw hv hDist
    have L := original_pair_cut_in_squared_mass_coordinate S B M t a b δ s M0 Tx.le A B₀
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
  have DER (t : ℝ) (T : 0<t)
      (W' : s∈Ioo (4*lowest S t) (firstWindowUpper S B t a b T.le)) :
      HasDerivAt f (-(M/(8*Real.pi))*windowTail g s (lowest S t)) t := by
    obtain ⟨_,A₁,A₂,I,J⟩ := local_tail_and_chart_facts S B t a b s T A B₀ W' hv hDist
    exact pair_held_window_first_derivative s M t (actualMatterSlope S B t) C g (lowest S)
      (actual_matter_hasDerivAt S B t T hv hDist)
      (chart_inverts_actual S B t T.le hv hDist) HC HG A₁ A₂ I J
  have D₁ := (DER x X W).congr_of_eventuallyEq EQ
  have DP : ∀ᶠ t in 𝓝 x, HasDerivAt f (-(M/(8*Real.pi))*windowTail g s (lowest S t)) t :=
    N.mono fun t ⟨T,W'⟩=>DER t T W'
  obtain ⟨_,_,R,I,_⟩ := local_tail_and_chart_facts S B x a b s X A B₀ W hv hDist
  have J := pair_held_window_second_derivative s M x C g (lowest S) (actualMatterSlope S B)
    (actual_matter_hasDerivAt S B x X hv hDist) HG R I DP
  refine ⟨D₁,?_⟩
  have E : g m=r/matterVelocity s m := rfl
  rw [E] at J
  convert J.congr_of_eventuallyEq EQ.deriv using 1
  ring

/-- The actual signed pulse ratio for a fixed invariant and the same
calibrated mass shift. Both phase-sensitive odd responses have already
been put in the isolated held channel. -/
theorem actual_pair_measured_pulse_formula
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s : ℝ) (M0 : 0<M) (X : 0<x) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le))
    (N : ∀ᶠ t in 𝓝 x, firstWindowScanOpen S B a b s t) :
    let m := lowest S x
    let r := actualMatterSlope S B x
    let ρ := fun t=>actualHeldPairDensity S M t a b s
    let P := -16*Real.pi/(M*s*matterVelocity s m)*(deriv ρ x/r)
    P = pulseAverage (fun u=>physicalCutProjector S B (m+(s/4-m)*u)/r) ∧
    0<P ∧ P<1 := by
  intro m r ρ P
  let q := physicalCutProjector S B
  let g := physicalTailAmplitude S B s
  let d := min a b
  have rP : 0<r := (actual_rank_one_matter_curvature S B x X hv hDist).1
  have V := local_tail_and_chart_facts S B x a b s X A B₀ W hv hDist
  have S0 := V.1
  have V0 := matterVelocity_pos s m S0 W.1
  have T := (actual_held_pair_scan_derivatives S B M x a b δ s M0 X A B₀ D G hv hDist W N).1
  have P₂ : P=(2/(s*matterVelocity s m))*(∫ y in Ioo m (s/4),q y/matterVelocity s y)/r := by
    unfold P
    rw [T.deriv]
    unfold windowTail
    rw [intervalIntegral.integral_of_le (by linarith [W.1]),integral_Ioc_eq_integral_Ioo]
    change -16*Real.pi/(M*s*matterVelocity s m)*
        ((-(M/(8*Real.pi))*(∫ y in Ioo m (s/4),q y/matterVelocity s y))/r) = _
    field_simp [M0.ne',S0.ne',V0.ne',rP.ne',Real.pi_ne_zero]
    ring
  have Eq : P=pulseAverage (fun u=>q (m+(s/4-m)*u)/r) := by
    rw [P₂,actual_mass_tail_to_pulse_average q s m S0 W.1]
    unfold pulseAverage
    simp_rw [←mul_div_assoc,integral_div]
  have Y : s/4≤lowest S (x+d) := by
    have U := (W.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    unfold d
    linarith
  have t₀ : 0<s/4-m := by linarith [W.1]
  have Bounds (u : ℝ) (U : u∈Icc (0:ℝ) 1) :
      m+(s/4-m)*u∈Icc m (lowest S (x+d)) := by
    have T₀ := mul_nonneg t₀.le U.1
    have T₁ := mul_le_mul_of_nonneg_left U.2 t₀.le
    exact ⟨by linarith,by linarith⟩
  have C (u : ℝ) (U : u∈Icc (0:ℝ) 1) :=
    (on_actual_chart_range_continuity S B x d (m+(s/4-m)*u) X.le (lt_min A B₀).le
      (Bounds u U) hv hDist).2
  have F : ContinuousOn (fun u=>q (m+(s/4-m)*u)/r) (Icc (0:ℝ) 1) := by
    intro u U
    let L := fun t : ℝ=>m+(s/4-m)*t
    have LC : ContinuousAt L u := by unfold L; fun_prop
    have QC : ContinuousAt q (L u) := C u U
    exact (((QC.comp LC)).div_const r).continuousWithinAt
  have L (u : ℝ) (U : u∈Ioo (0:ℝ) 1) :
      0<q (m+(s/4-m)*u)/r ∧ q (m+(s/4-m)*u)/r<1 := by
    have Ct : ContinuousOn (lowest S) (Icc x (x+d)) :=
      (lowest_lip_domain S).continuousOn.mono (fun _ T=>X.le.trans T.1)
    obtain ⟨c,Cc,E⟩ := intermediate_value_Icc (show x≤x+d by linarith [lt_min A B₀]) Ct
      (Bounds u (Ioo_subset_Icc_self U))
    have H₀ : x<c := by
      apply Cc.1.lt_of_ne
      intro I
      rw [← I] at E
      linarith [mul_pos t₀ U.1]
    have Q : 0<actualMatterSlope S B c :=
      (actual_rank_one_matter_curvature S B c (X.trans H₀) hv hDist).1
    have Qa := actual_matter_slope_strictly_falls S B hv hDist
      (show x∈Ici (0:ℝ) from X.le) (show c∈Ici (0:ℝ) from (X.trans H₀).le) H₀
    rw [← E]
    exact ⟨div_pos Q rP,(div_lt_one rP).2 Qa⟩
  exact ⟨Eq,Eq.symm ▸ pulse_average_strict_unit_band _ F L⟩

/-- With the same held matter and fixed drive calibration, the actual
normalized pulse is strictly decreasing between two resolved probes. -/
theorem actual_two_band_normalized_pulse_shape
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x a b δ s₁ s₂ : ℝ)
    (M0 : 0<M) (X : 0<x) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W₁ : s₁∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le))
    (W₂ : s₂∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le))
    (N₁ : ∀ᶠ t in 𝓝 x,firstWindowScanOpen S B a b s₁ t)
    (N₂ : ∀ᶠ t in 𝓝 x,firstWindowScanOpen S B a b s₂ t)
    (S₁₂ : s₁<s₂) :
    let m := lowest S x
    let r := actualMatterSlope S B x
    let P := fun s=>-16*Real.pi/(M*s*matterVelocity s m)*
      (deriv (fun t=>actualHeldPairDensity S M t a b s) x/r)
    0<P s₂ ∧ P s₂<P s₁ ∧ P s₁<1 := by
  intro m r P
  let d := min a b
  let q := physicalCutProjector S B
  let f := fun s u=>q (m+(s/4-m)*u)/r
  have rp : 0<r := (actual_rank_one_matter_curvature S B x X hv hDist).1
  have range (s : ℝ) (J : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le))
      (u : ℝ) (U : u∈Icc (0:ℝ) 1) : m+(s/4-m)*u∈Icc m (lowest S (x+d)) := by
    have V : 0<s/4-m := by linarith [J.1]
    have R := (J.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    unfold d at *
    exact ⟨by linarith [mul_nonneg V.le U.1], by linarith [mul_le_mul_of_nonneg_left U.2 V.le]⟩
  have cf (s : ℝ) (J : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le)) :
      ContinuousOn (f s) (Icc (0:ℝ) 1) := by
    intro u U
    let F := fun v : ℝ=>m+(s/4-m)*v
    have C : ContinuousAt q (F u) := (on_actual_chart_range_continuity S B x d (F u) X.le
      (lt_min A B₀).le (range s J u U) hv hDist).2
    have V : ContinuousAt F u := by unfold F; fun_prop
    exact ((C.comp V).div_const r).continuousWithinAt
  have C₀ : ContinuousOn (lowest S) (Icc x (x+d)) :=
    (lowest_lip_domain S).continuousOn.mono (fun _ T=>X.le.trans T.1)
  have d0 : x≤x+d := by linarith [show 0<d from lt_min A B₀]
  have hF (u : ℝ) (U : u∈Ioo (0:ℝ) 1) : f s₂ u<f s₁ u := by
    obtain ⟨c₁,I₁,E₁⟩ := intermediate_value_Icc d0 C₀ (range s₁ W₁ u (Ioo_subset_Icc_self U))
    obtain ⟨c₂,I₂,E₂⟩ := intermediate_value_Icc d0 C₀ (range s₂ W₂ u (Ioo_subset_Icc_self U))
    have H : lowest S c₁<lowest S c₂ := by
      rw [E₁,E₂]
      linarith [mul_pos (sub_pos.2 (show s₁/4<s₂/4 by linarith)) U.1]
    have C₁ : 0≤c₁ := X.le.trans I₁.1
    have C₂ : 0≤c₂ := X.le.trans I₂.1
    have C₁₂ : c₁<c₂ := by
      by_contra! N
      exact H.not_ge (lowest_monotone S C₂ N)
    have R := actual_matter_slope_strictly_falls S B hv hDist C₁ C₂ C₁₂
    unfold f q
    rw [←E₁,←E₂]
    exact div_lt_div_of_pos_right R rp
  have E₁ := actual_pair_measured_pulse_formula S B M x a b δ s₁ M0 X A B₀ D G hv hDist W₁ N₁
  have E₂ := actual_pair_measured_pulse_formula S B M x a b δ s₂ M0 X A B₀ D G hv hDist W₂ N₂
  refine ⟨E₂.2.1,?_,E₁.2.2⟩
  have J₁ : P s₁=pulseAverage (f s₁) := E₁.1
  have J₂ : P s₂=pulseAverage (f s₂) := E₂.1
  rw [J₁,J₂]
  exact pulse_average_strict_mono_open _ _ (cf s₂ W₂) (cf s₁ W₁) hF

theorem actual_first_window_second_derivative_contrast
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s : ℝ) (M0 : 0<M) (X : 0<x) (A : 0<a) (B₀ : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b X.le))
    (N : ∀ᶠ t in 𝓝 x, firstWindowScanOpen S B a b s t) :
    let y := lowest S x
    let r := actualMatterSlope S B x
    let r' := deriv (actualMatterSlope S B) x
    let V := matterVelocity s y
    let k := 8*Real.pi*V/(M*r^2)
    let ρ := fun t=>actualHeldPairDensity S M t a b s
    let πp := fun t=>if H : 0≤t then poleTraceDensity S M t a b H A.le B₀.le s else 0
    k*deriv (deriv ρ) x=1 ∧
    k*deriv (deriv πp) x=1-(s-4*y)*r'/(2*r^2) ∧ 1<1-(s-4*y)*r'/(2*r^2) := by
  intro y r r' V k ρ πp
  have V0 := local_tail_and_chart_facts S B x a b s X A B₀ W hv hDist
  have S0 := V0.1
  have VP := matterVelocity_pos s y S0 W.1
  have T := actual_rank_one_matter_curvature S B x X hv hDist
  have R' : HasDerivAt (actualMatterSlope S B) r' x := by
    unfold r'
    rw [T.2.1.deriv]
    exact T.2.1
  have RP : r'<0 := by unfold r'; rw [T.2.1.deriv]; exact T.2.2
  have M' := actual_matter_hasDerivAt S B x X hv hDist
  have C : ∀ᶠ t in 𝓝 x, HasDerivAt (lowest S) (actualMatterSlope S B t) t := by
    filter_upwards [Ioi_mem_nhds X] with t T
    exact actual_matter_hasDerivAt S B t T hv hDist
  have E := (actual_held_pair_scan_derivatives S B M x a b δ s M0 X A B₀ D G hv hDist W N).2
  have EP := bright_pole_holder_curvature s M x (lowest S) (actualMatterSlope S B) r'
    S0 W.1 M' R' C
  have Pc : πp =ᶠ[𝓝 x] fun t=>M*Section16PoleOnset.phi s (lowest S t) := by
    filter_upwards [N] with t ⟨T,W'⟩
    change (if H : 0≤t then poleTraceDensity S M t a b H A.le B₀.le s else 0)=_
    rw [dite_eq_left T.le]
    exact (actual_compliance_dark_poles_bright_in_window S B M t a b δ s T.le A B₀ D G W').2
  have Eπ := EP.congr_of_eventuallyEq Pc.deriv
  have V₂ : V^2=1-4*y/s :=
    Real.sq_sqrt (sub_nonneg.2 ((div_le_iff₀ S0).2 (by simpa using W.1.le)))
  rw [E.deriv,Eπ.deriv]
  have Q : M/(8*Real.pi)*r^2/V=M*r^2/(8*Real.pi*V) := by
    field_simp [Real.pi_ne_zero,VP.ne']
  change k*(M/(8*Real.pi)*r^2/V)=1 ∧ _
  rw [Q]
  exact second_load_response_exact_normalization s M y r r' V W.1 M0 T.1 VP V₂ S0 RP

#print axioms actual_held_pair_scan_derivatives
#print axioms actual_pair_measured_pulse_formula
#print axioms actual_two_band_normalized_pulse_shape
#print axioms actual_first_window_second_derivative_contrast
end
end SAQG.Full.Dynamics.Section31
