import Dynamics.Section31PhysicalAbelCoordinate
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Original three:compare/three:order: strict timelike ordering of the
actual unpulsed response of the same finite prepared specimen. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandContactMeasure SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open Section16PoleOnset Section16LoadedPoles
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- For every intermediate squared mass of the first opening, find the
physical load, including endpoints, without a conjectured inverse branch. -/
theorem original_first_chart_mass_lifts (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x d : ℝ) (hx : 0≤x) (D : 0<d) (hv : ∀ i,0<S.w i)
    (hd : Injective (baseGap S)) {y : ℝ}
    (Y : y ∈ Icc (lowest S x) (lowest S (x+d))) :
    ∃ c ∈ Icc x (x+d), lowest S c=y ∧ physicalLoadInverse S B y=c ∧
      physicalCutProjector S B y=actualMatterSlope S B c := by
  obtain ⟨c,C,E⟩ := intermediate_value_Icc (show x≤x+d by linarith)
    ((lowest_lip_domain S).continuousOn.mono (fun _ T=>hx.trans T.1)) Y
  refine ⟨c,C,E,?_,?_⟩
  · rw [←E,physicalLoadInverse,chart_inverts_actual S B c (hx.trans C.1) hv hd]
  · rw [←E]
    rfl

theorem original_first_numerator_continuous (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x d : ℝ) (hx : 0≤x) (D : 0<d) (hv : ∀ i,0<S.w i)
    (hd : Injective (baseGap S)) :
    ContinuousOn (fun y=>(physicalLoadInverse S B y-x)*physicalCutProjector S B y)
      (Icc (lowest S x) (lowest S (x+d))) := by
  intro y Y
  obtain ⟨c,C,E,_,_⟩ := original_first_chart_mass_lifts S B x d hx D hv hd Y
  obtain ⟨G,_,J,Q,_⟩ := actual_first_chart_data S B c (hx.trans C.1) hv hd
  rw [E] at G J Q
  exact (((load_chart_hasDerivAt S B.first y G J.ne').continuousAt.sub continuousAt_const).mul
    ((chart_slope_hasDerivAt S B.first y G J.ne').continuousAt.inv₀ Q.ne')).continuousWithinAt

/-- Strict comparison of the literal Abel numerators, from the mean
value theorem on the actual concave lowest matter eigenvalue. -/
theorem original_first_numerator_strict (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x d : ℝ) (hx : 0≤x) (D : 0<d) (hv : ∀ i,0<S.w i)
    (hd : Injective (baseGap S)) {y : ℝ}
    (Y : y ∈ Ioc (lowest S x) (lowest S (x+d))) :
    0 < (physicalLoadInverse S B y-x)*physicalCutProjector S B y ∧
    (physicalLoadInverse S B y-x)*physicalCutProjector S B y < y-lowest S x := by
  obtain ⟨c,C,E,A,B₁⟩ := original_first_chart_mass_lifts S B x d hx D hv hd ⟨Y.1.le,Y.2⟩
  have xc : x<c := by
    apply lt_of_le_of_ne C.1
    intro e
    have n : lowest S x < y := Y.1
    exact n.ne (by rw [e]; exact E)
  have Lc : ContinuousOn (lowest S) (Icc x c) := by
    apply (lowest_lip_domain S).continuousOn.mono
    intro p Hp
    exact hx.trans Hp.1
  have Di (t : ℝ) (T : t ∈ Ioo x c) : HasDerivAt (lowest S) (actualMatterSlope S B t) t :=
    actual_matter_hasDerivAt S B t (hx.trans_lt T.1) hv hd
  obtain ⟨t,T,L⟩ := exists_hasDerivAt_eq_slope (lowest S) (actualMatterSlope S B) xc Lc Di
  have D₀ : 0 < chartSlope S B.first (lowest S c) :=
    (actual_first_chart_data S B c (hx.trans C.1) hv hd).2.2.2.1
  have P : 0<actualMatterSlope S B c := inv_pos.2 D₀
  have ht : t ∈ Ici 0 := hx.trans T.1.le
  have hC : c ∈ Ici 0 := hx.trans C.1
  have J : actualMatterSlope S B c < actualMatterSlope S B t :=
    actual_matter_slope_strictly_falls S B hv hd ht hC T.2
  rw [L,E] at J
  have Z : actualMatterSlope S B c*(c-x)<y-lowest S x :=
    (lt_div_iff₀ (sub_pos.2 xc)).1 J
  rw [A,B₁]
  exact ⟨mul_pos (sub_pos.2 xc) P, (mul_comm (c-x) (actualMatterSlope S B c)) ▸ Z⟩

/-- Evaluation of the pole integral in three:compare, using only
the same normalized square-root velocity used for the actual pair. -/
theorem original_pole_cut_in_squared_mass_coordinate (M s m : ℝ)
    (S : 0<s) (W : 4*m<s) :
    M/(8*Real.pi)*(∫ y in Ioo m (s/4),(y-m)/matterVelocity s y)=M*phi s m := by
  let d := s/4-m
  let v := matterVelocity s m
  have V : 0<v := matterVelocity_pos s m S W
  have DD : v^2=1-4*m/s := by
    unfold v matterVelocity
    exact Real.sq_sqrt (by apply sub_nonneg.2; exact (div_le_iff₀ S).2 (by simpa only [one_mul] using W.le))
  have J := actual_mass_tail_to_pulse_average (fun y=>y-m) s m S W
  change 2/(s*v)*(∫ y in Ioo m (s/4),(y-m)/matterVelocity s y) =
    pulseAverage (fun u=>m+d*u-m) at J
  rw [show (fun u=>m+d*u-m)=(fun u=>(0:ℝ)+d*u) from funext fun u=>by ring,
    pulse_average_affine,zero_add] at J
  have I : (∫ y in Ioo m (s/4),(y-m)/matterVelocity s y) = s*v*d/3 := by
    apply (mul_left_cancel₀ (by positivity : (2/(s*v))≠0))
    rw [J]
    field_simp [S.ne',V.ne']
  have R : (max (1-4*m/s) 0)^((3:ℝ)/2)=v^3 := by
    have Q : 0<1-4*m/s := sub_pos.2 ((div_lt_iff₀ S).2 (by simpa only [one_mul] using W))
    rw [max_eq_left Q.le,show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add Q,
      Real.rpow_one,←Real.sqrt_eq_rpow,← show matterVelocity s m = Real.sqrt (1-4*m/s) from rfl,
      ←DD]
    ring
  rw [I,phi,R]
  have HR : s*v^2=4*d := by rw [DD]; unfold d; field_simp [S.ne']
  rw [show d=s*v^2/4 by linarith only [HR]]
  ring

/-- Actual strict unpulsed response ordering on the same held full
first window. Its pair entry is the complex lower lip of the current
actual preparation, not a freely chosen first-edge spectrum. -/
theorem original_first_window_three_strict_cuts
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s : ℝ) (M0 : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Injective (baseGap S))
    (H : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
    (∫ r, ∫ y, Section16Reciprocal.lowerLipStrength s (y+x+r.1+r.2)
        ∂(guideCDF S.dynamics δ D (S.dynamics_gap δ G)).measure
      ∂exposureMeasure a b)=0 ∧
    0<(-2)*(pairLipValue (clampedRepresentative S x a b) M s ((s-4*lowest S x)/2)).im ∧
    (-2)*(pairLipValue (clampedRepresentative S x a b) M s ((s-4*lowest S x)/2)).im <
      poleTraceDensity S M x a b hx ha.le hb.le s := by
  let m := lowest S x
  let d := s/4-m
  let q := fun y=>(physicalLoadInverse S B y-x)*physicalCutProjector S B y
  have DP : 0<min a b := lt_min ha hb
  have S0 : 0<s := by
    have Q : 0<m := by unfold m; rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
    linarith [H.1]
  have TOP : s/4<lowest S (x+min a b) := by
    have T := (H.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    linarith
  have F : ContinuousOn q (Icc m (s/4)) :=
    (original_first_numerator_continuous S B x (min a b) hx DP hv hDist).mono
      (fun _ Y=>⟨Y.1,Y.2.trans TOP.le⟩)
  have Z : ContinuousOn (fun _ : ℝ=> (0:ℝ)) (Icc m (s/4)) := continuousOn_const
  have P : ContinuousOn (fun y : ℝ=>y-m) (Icc m (s/4)) := by fun_prop
  have Map : MapsTo (fun u : ℝ=>m+d*u) (Icc (0:ℝ) 1) (Icc m (s/4)) := by
    intro u U
    have d0 : 0<d := by unfold d; linarith [H.1]
    have I := mul_nonneg d0.le U.1
    have J := mul_le_mul_of_nonneg_left U.2 d0.le
    rw [mul_one] at J
    exact ⟨by change m≤m+d*u; linarith,by change m+d*u≤s/4; unfold d at J ⊢; linarith only [J]⟩
  have Map' (u : ℝ) (U : u∈Ioo (0:ℝ) 1) : m+d*u ∈ Ioc m (lowest S (x+min a b)) := by
    have d0 : 0<d := by unfold d; linarith [H.1]
    exact ⟨by change m<m+d*u; linarith only [mul_pos d0 U.1],
      (Map (Ioo_subset_Icc_self U)).2.trans TOP.le⟩
  have C : ContinuousOn (fun u : ℝ=>m+d*u) (Icc (0:ℝ) 1) := by fun_prop
  have A := pulse_average_strict_mono_open _ _ (Z.comp C Map) (F.comp C Map)
    (fun u U=>(original_first_numerator_strict S B x (min a b) hx DP hv hDist (Map' u U)).1)
  have B₀ := pulse_average_strict_mono_open _ _ (F.comp C Map) (P.comp C Map)
    (fun u U=>(original_first_numerator_strict S B x (min a b) hx DP hv hDist (Map' u U)).2)
  let k := 2/(s*matterVelocity s m)
  have k0 : 0<k := by unfold k; positivity [matterVelocity_pos s m S0 H.1]
  have TQ := actual_mass_tail_to_pulse_average q s m S0 H.1
  have TP := actual_mass_tail_to_pulse_average (fun y=>y-m) s m S0 H.1
  change k * _ = _ at TQ TP
  have Zero : pulseAverage (fun _=>0)=0 := by simpa using pulse_average_affine 0 0
  change pulseAverage (fun _=>0)<pulseAverage (fun u=>q (m+d*u)) at A
  change pulseAverage (fun u=>q (m+d*u))<pulseAverage (fun u=>m+d*u-m) at B₀
  rw [Zero,←TQ] at A
  rw [←TQ,←TP] at B₀
  have PQ := pos_of_mul_pos_right A k0.le
  have PP := lt_of_mul_lt_mul_left B₀ k0.le
  obtain ⟨Dark,Bright⟩ := actual_compliance_dark_poles_bright_in_window S B M x a b δ s hx ha hb D G H
  rw [original_pair_cut_in_squared_mass_coordinate S B M x a b δ s M0 hx ha hb D G hv hDist H,
    Bright,←original_pole_cut_in_squared_mass_coordinate M s m S0 H.1]
  exact ⟨Dark, mul_pos (by positivity) PQ, mul_lt_mul_of_pos_left PP (by positivity)⟩

#print axioms original_first_chart_mass_lifts
#print axioms original_first_numerator_continuous
#print axioms original_first_numerator_strict
#print axioms original_pole_cut_in_squared_mass_coordinate
#print axioms original_first_window_three_strict_cuts
end
end SAQG.Full.Dynamics.Section31
