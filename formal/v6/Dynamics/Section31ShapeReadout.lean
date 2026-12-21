import Dynamics.Section31OriginalShape

/-! Exact inverse-load elasticity and the gain-free same-body readout
of the original unpulsed comparison (three:average, lines 8336–8377). -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandContactMeasure SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart SAQG.Full.Dynamics.LowestLoadedRatio
open Section16PoleOnset Section16LoadedPoles
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_first_ratio_is_inverse_elasticity
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x d h : ℝ)
    (hx : 0≤x) (D : 0<d) (hv : ∀ i,0<S.w i) (hd : Injective (baseGap S))
    (H : h∈Ioo (0:ℝ) (lowest S (x+d)-lowest S x)) :
    let A := fun t=>physicalLoadInverse S B (lowest S x+t)-x
    let A₁ := chartSlope S B.first (lowest S x+h)
    HasDerivAt A A₁ h ∧ 0<A₁ ∧ firstPairRatio S B x h = A h/(h*A₁) := by
  intro A A₁
  have Y : lowest S x+h ∈ Icc (lowest S x) (lowest S (x+d)) :=
    ⟨by linarith [H.1],by linarith [H.2]⟩
  obtain ⟨c,C,E,_,_⟩ := original_first_chart_mass_lifts S B x d hx D hv hd Y
  obtain ⟨G,_,J,Q,_⟩ := actual_first_chart_data S B c (hx.trans C.1) hv hd
  rw [E] at G J Q
  have Aderiv : HasDerivAt A A₁ h := by
    change HasDerivAt (fun t=>loadChart S B.first (lowest S x+t)-x) A₁ h
    have F := ((load_chart_hasDerivAt S B.first (lowest S x+h) G J.ne').comp h
      ((hasDerivAt_id h).const_add (lowest S x))).sub_const x
    simpa only [id_eq,Function.comp_apply,mul_one] using F
  have N := actual_first_ratio_is_exact_mass_coordinate S B x d h hx D H hv hd
  change h * firstPairRatio S B x h = A h * A₁⁻¹ at N
  refine ⟨Aderiv,Q,?_⟩
  apply (mul_left_cancel₀ H.1.ne')
  rw [N]
  field_simp [H.1.ne',Q.ne']

/-- An identical independently calibrated multiplicative receiver gain
cancels between the two bright bands. No variable gain is cancelled. -/
theorem original_same_gain_band_ratio (g r₁ r₂ p₁ p₂ : ℝ) (hg : g≠0) :
    (g*r₁/p₁)/(g*r₂/p₂)=(r₁/p₁)/(r₂/p₂) := by
  rw [mul_div_assoc g r₁ p₁,mul_div_assoc g r₂ p₂,mul_div_mul_left _ _ hg]

/-- Dividing by the independently fixed one-body pole shape gives
zero, an actual strictly decreasing pair, and the same constant M. -/
theorem actual_same_specimen_unpulsed_readouts
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s t : ℝ) (M0 : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hd : Injective (baseGap S))
    (Hs : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx))
    (Ht : t∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) (hst : s<t) :
    let m := lowest S x
    let pair := fun v=>(-2)*(pairLipValue (clampedRepresentative S x a b) M v ((v-4*m)/2)).im
    let pole := fun v=>poleTraceDensity S M x a b hx ha.le hb.le v
    let ν := fun v=> ∫ r, ∫ y, Section16Reciprocal.lowerLipStrength v (y+x+r.1+r.2)
        ∂(guideCDF S.dynamics δ D (S.dynamics_gap δ G)).measure ∂exposureMeasure a b
    ν s/phi s m=0 ∧ ν t/phi t m=0 ∧ pole s/phi s m=M ∧ pole t/phi t m=M ∧
      0<pair t/phi t m ∧ pair t/phi t m<pair s/phi s m := by
  intro m pair pole ν
  have cut (v : ℝ) (H : v∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
      ν v=0 ∧ 0<pair v ∧ pair v<pole v :=
    original_first_window_three_strict_cuts S B M x a b δ v M0 hx ha hb D G hv hd H
  have Eq (v : ℝ) (H : v∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
      pole v=M*phi v m :=
    (actual_compliance_dark_poles_bright_in_window S B M x a b δ v hx ha hb D G H).2
  have Pos (v : ℝ) (H : v∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
      0<phi v m := by
    have Oh := (cut v H).2.1.trans (cut v H).2.2
    rw [Eq v H] at Oh
    exact pos_of_mul_pos_right Oh M0.le
  have Ord : pair t/pole t < pair s/pole s :=
    actual_unpulsed_two_band_ratio_strict S B M x a b δ s t M0 hx ha hb D G hv hd Hs Ht hst
  have scale (v : ℝ) (H : v∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
      pair v/phi v m=M*(pair v/pole v) := by
    rw [Eq v H]
    field_simp [M0.ne',(Pos v H).ne']
  rw [(cut s Hs).1,(cut t Ht).1,zero_div,zero_div]
  refine ⟨rfl,rfl,by rw [Eq s Hs,mul_div_cancel_right₀ _ (Pos s Hs).ne'],
    by rw [Eq t Ht,mul_div_cancel_right₀ _ (Pos t Ht).ne'],
    div_pos (cut t Ht).2.1 (Pos t Ht),?_⟩
  rw [scale s Hs,scale t Ht]
  exact mul_lt_mul_of_pos_left Ord M0

#print axioms original_first_ratio_is_inverse_elasticity
#print axioms original_same_gain_band_ratio
#print axioms actual_same_specimen_unpulsed_readouts
end
end SAQG.Full.Dynamics.Section31
