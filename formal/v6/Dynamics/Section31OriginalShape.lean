import Dynamics.Section31OriginalShapeAverage
import Dynamics.MovingShearGapChart

/-! Strict original unpulsed band shape. Recenter the identical
rank-one matrix at the held load, as already checked in §30. The
recentered formula proves monotonicity by finite positive sums, without
requiring a generic power series or a fitted collection of poles. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandContactMeasure SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open Section16PoleOnset Section16LoadedPoles
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Within the true two-constituent window, the moving Abel mass width
is below the next measured one-body level of the centered specimen. -/
theorem physical_first_window_width_bounds (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b s : ℝ) (hx : 0≤x)
    (H : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
    0<s/4-lowest S x ∧
    s/4-lowest S x<lowest S (x+min a b)-lowest S x ∧
    s/4-lowest S x<gapAt S B x hx := by
  let m := lowest S x
  let j := secondIndex S B x hx
  let v := (loadedPort S x hx).mass j
  have M : m≤v := (lowest_eq S x hx).le.trans (firstIndex_min S x hx j)
  have V : 0≤v := ((loadedPort S x hx).positive j).le
  have W₀ : Real.sqrt m≤Real.sqrt v := Real.sqrt_le_sqrt M
  have W₁ : Real.sqrt m+Real.sqrt v≤Real.sqrt v+Real.sqrt v := by linarith only [W₀]
  have W₂ : 0≤Real.sqrt m+Real.sqrt v := add_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg v)
  have W : (Real.sqrt m+Real.sqrt v)^2≤4*v := by
    calc
      _ ≤ (Real.sqrt v+Real.sqrt v)^2 := pow_le_pow_left₀ W₂ W₁ 2
      _ = _ := by nlinarith only [Real.sq_sqrt V]
  have U : s < min (4*lowest S (x+min a b)) ((Real.sqrt m+Real.sqrt v)^2) :=
    H.2.trans_le (min_le_left _ _)
  have U₁ : s<4*lowest S (x+min a b) := U.trans_le (min_le_left _ _)
  have U₂ : s<(Real.sqrt m+Real.sqrt v)^2 := U.trans_le (min_le_right _ _)
  refine ⟨by linarith only [H.1],by linarith only [U₁],?_⟩
  change s/4-m<v-m
  linarith only [U₂.trans_le W]

/-- The actual unpulsed response profile u*(h) falls strictly with
increasing h, on the exact shared support range. -/
theorem physical_first_profile_strictAnti (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hv : ∀ i,0<S.w i) (hDist : Injective (baseGap S)) :
    StrictAntiOn (firstPairRatio S B x)
      (Ioo 0 (min (lowest S (x+min a b)-lowest S x) (gapAt S B x hx))) := by
  intro h H k K hk
  let q := chartWeight S B x
  let X := higherReturn S x hx
  let Y := higherReturnSlope S x hx
  have Htop := lt_min_iff.mp H.2
  have Ktop := lt_min_iff.mp K.2
  obtain ⟨U,_,Upos,_⟩ := original_window_ratio_centre S B x a b hx ha hb hv hDist h
    ⟨H.1,Htop.1⟩ Htop.2
  obtain ⟨V,_,_,_⟩ := original_window_ratio_centre S B x a b hx ha hb hv hDist k
    ⟨K.1,Ktop.1⟩ Ktop.2
  change firstPairRatio S B x h = _ at U
  change firstPairRatio S B x k = _ at V
  rw [U,V]
  have Xh : 0<X h := (original_return_positive S B x hx hv hDist Htop.2).1
  have Yh : 0≤Y h := (original_return_positive S B x hx hv hDist Htop.2).2
  have Yk : 0≤Y k := (original_return_positive S B x hx hv hDist Ktop.2).2
  have hkX : X h≤X k := by
    unfold X higherReturn
    apply Finset.sum_le_sum
    intro i I
    have J := return_denom_pos S B x hx Ktop.2 i (Finset.mem_erase.mp I).1
    apply div_le_div_of_nonneg_left ((loadedPort S x hx).p_nonneg i) J
    linarith
  have hkY : Y h≤Y k := by
    unfold Y higherReturnSlope
    apply Finset.sum_le_sum
    intro i I
    have J := return_denom_pos S B x hx Ktop.2 i (Finset.mem_erase.mp I).1
    apply div_le_div_of_nonneg_left ((loadedPort S x hx).p_nonneg i) (sq_pos_of_pos J)
    apply pow_le_pow_left₀ J.le (by linarith) 2
  have Nh : 0<q+h^2*Y h := add_pos_of_pos_of_nonneg
    (actual_first_projector_pos S B x hx hv hDist) (mul_nonneg (sq_nonneg h) Yh)
  have Nk : 0<q+k^2*Y k := add_pos_of_pos_of_nonneg
    (actual_first_projector_pos S B x hx hv hDist) (mul_nonneg (sq_nonneg k) Yk)
  have NP : 0<q-h*X h := by
    change 0<(q-h*X h)/(q+h^2*Y h) at Upos
    exact (div_pos_iff.mp Upos).elim And.left (fun T=>(Nh.not_gt T.2).elim)
  have J : h*X h<k*X k :=
    (mul_lt_mul_of_pos_right hk Xh).trans_le (mul_le_mul_of_nonneg_left hkX K.1.le)
  have L : q+h^2*Y h≤q+k^2*Y k :=
    add_le_add_right (mul_le_mul (pow_le_pow_left₀ H.1.le hk.le 2) hkY Yh (sq_nonneg k)) q
  change (q-k*X k)/(q+k^2*Y k)<(q-h*X h)/(q+h^2*Y h)
  exact (div_lt_div_of_pos_right (sub_lt_sub_left J q) Nk).trans_le
    (div_le_div_of_nonneg_left NP.le Nh L)

/-- Two distinct invariant frequencies in the *same actual first band*
give strictly different unpulsed pair/pole ratios. This is the original
two-band gain-independent shape, not the mixed pulse derivative. -/
theorem actual_unpulsed_two_band_ratio_strict
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s t : ℝ) (M0 : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Injective (baseGap S))
    (Hs : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx))
    (Ht : t∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) (hst : s<t) :
    ((-2)*(pairLipValue (clampedRepresentative S x a b) M t ((t-4*lowest S x)/2)).im) /
      poleTraceDensity S M x a b hx ha.le hb.le t <
    ((-2)*(pairLipValue (clampedRepresentative S x a b) M s ((s-4*lowest S x)/2)).im) /
      poleTraceDensity S M x a b hx ha.le hb.le s := by
  rw [actual_unpulsed_pair_pole_beta_ratio S B M x a b δ t M0 hx ha hb D G hv hDist Ht,
    actual_unpulsed_pair_pole_beta_ratio S B M x a b δ s M0 hx ha hb D G hv hDist Hs]
  let m := lowest S x
  let d := lowest S (x+min a b)-m
  let ds := s/4-m
  let dt := t/4-m
  obtain ⟨S0,SD,SG⟩ := physical_first_window_width_bounds S B x a b s hx Hs
  obtain ⟨T0,TD,TG⟩ := physical_first_window_width_bounds S B x a b t hx Ht
  obtain ⟨_,_,⟨C,L⟩,_⟩ := lowest_ratio_regular S B x (min a b) hx (lt_min ha hb) hv hDist
  have R : ContinuousOn (firstPairRatio S B x) (Icc 0 d) := L.continuousOn
  have CL (p : ℝ) : ContinuousOn (fun u : ℝ=>p*u) (Icc 0 1) := by fun_prop
  have MP (p : ℝ) (P : 0≤p) (PD : p≤d) :
      MapsTo (fun u : ℝ=>p*u) (Icc 0 1) (Icc 0 d) := by
    intro u U
    have L₀ : p*u≤p := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left U.2 P
    exact ⟨mul_nonneg P U.1,L₀.trans PD⟩
  have MM (p u : ℝ) (P : 0<p) (PD : p<d) (PG : p<gapAt S B x hx) (U : u∈Ioo (0:ℝ) 1) :
      p*u ∈ Ioo 0 (min d (gapAt S B x hx)) := by
    have Q : p*u<p := by simpa only [mul_one] using mul_lt_mul_of_pos_left U.2 P
    exact ⟨mul_pos P U.1,lt_min (Q.trans PD) (Q.trans PG)⟩
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply original_beta_average_strict _ _ (R.comp (CL dt) (MP dt T0.le TD.le))
    (R.comp (CL ds) (MP ds S0.le SD.le))
  intro u U
  exact physical_first_profile_strictAnti S B x a b hx ha hb hv hDist
    (MM ds u S0 SD SG U) (MM dt u T0 TD TG U)
    (mul_lt_mul_of_pos_right (show ds<dt by unfold ds dt; linarith) U.1)

#print axioms physical_first_window_width_bounds
#print axioms physical_first_profile_strictAnti
#print axioms actual_unpulsed_two_band_ratio_strict
end
end SAQG.Full.Dynamics.Section31
