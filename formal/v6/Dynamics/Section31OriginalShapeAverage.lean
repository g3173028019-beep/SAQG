import Dynamics.Section31PhysicalOrdering

/-! Original three:average on the same prepared three channel body:
the beta(2,1/2) weight is the physical unpulsed Abel numerator. -/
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

/-- A literal Abel integral to the lighter mass cutoff has no free
normalization: the actual pole is the same kernel with a linear numerator. -/
theorem original_pole_cut_identity (M s m : ℝ)
    (hs : 0<s) (W : 4*m<s) :
    M*phi s m = Threshold.firstWindowCut (fun _=>1) (4*m) M (s-4*m) := by
  let k := s-4*m
  let f := fun y => (y-m)/matterVelocity s y
  have KP : 0<k := sub_pos.2 W
  have T : (∫ y in Ioo m (s/4),f y) = ∫ h in Ioo (0:ℝ) (k/4), f (h+m) := by
    rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le (show m≤s/4 by linarith),
      ←intervalIntegral.integral_of_le (show (0:ℝ)≤k/4 by positivity),
      intervalIntegral.integral_comp_add_right,zero_add,show k/4+m=s/4 by unfold k; ring]
  rw [←original_pole_cut_in_squared_mass_coordinate M s m hs W]
  change M/(8*Real.pi)*(∫ y in Ioo m (s/4),f y) = _
  rw [T,Threshold.firstWindowCut,show 4*m+(s-4*m)=s by ring,
    show M*Real.sqrt s/(8*Real.pi)=M/(8*Real.pi)*Real.sqrt s by ring,mul_assoc]
  congr 1
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro h H
  have J : 0<k-4*h := by linarith only [H.2]
  have V : matterVelocity s (h+m)=Real.sqrt (k-4*h)/Real.sqrt s := by
    unfold matterVelocity k
    rw [show 1-4*(h+m)/s=((s-4*m)-4*h)/s by field_simp; ring]
    exact Real.sqrt_div (by exact J.le) _
  change (h+m-m)/matterVelocity s (h+m) =
    Real.sqrt s*(h*1/Real.sqrt (k-4*h))
  rw [V, add_sub_cancel_right]
  field_simp [(Real.sqrt_pos.2 hs).ne',(Real.sqrt_pos.2 J).ne']

/-- The original absolute pair and pole responses have exactly the
shared gain-free beta-weighted ratio (not the pulse ratio). -/
theorem actual_unpulsed_pair_pole_beta_ratio
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s : ℝ) (M0 : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Injective (baseGap S))
    (H : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
    ((-2)*(pairLipValue (clampedRepresentative S x a b) M s ((s-4*lowest S x)/2)).im) /
      poleTraceDensity S M x a b hx ha.le hb.le s =
      3/4 * (∫ u in Ioo (0:ℝ) 1, Threshold.betaWeight u *
        firstPairRatio S B x ((s/4-lowest S x)*u)) := by
  let m := lowest S x
  let k := s-4*m
  have KP : 0<k := sub_pos.2 H.1
  have hs : 0<s := by
    have Q : 0<m := by unfold m; rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
    linarith [H.1]
  have E := (actual_compliance_dark_poles_bright_in_window S B M x a b δ s hx ha hb D G H).2
  have P := (actual_pair_first_window_lip_profile S B M x a b δ s M0 hx ha hb D G hv hDist H).2
  rw [P,E,original_pole_cut_identity M s m hs H.1]
  change Threshold.firstWindowCut _ (4*m) M k / Threshold.firstWindowCut _ (4*m) M k = _
  rw [Threshold.loaded_cut_exact _ _ _ _ KP,Threshold.loaded_cut_exact _ _ _ _ KP]
  simp only [mul_one,Threshold.beta_weight_mass]
  have Eq : 4*m+k=s := by unfold k; ring
  have VS : 0<Real.sqrt (4*m+k) := by rw [Eq]; exact Real.sqrt_pos.2 hs
  have V : 0<M*Real.sqrt (4*m+k)/(128*Real.pi)*(k*Real.sqrt k) := by positivity
  rw [show (fun u : ℝ=>Threshold.betaWeight u * firstPairRatio S B x (k*u/4)) =
      (fun u=>Threshold.betaWeight u * firstPairRatio S B x ((s/4-lowest S x)*u)) by
    funext u
    congr 2
    unfold k m
    ring]
  field_simp [VS.ne', V.ne']

/-- Beta-weighted strict comparison from pointwise strict comparison
of two continuous unpulsed profiles. The endpoint has no artificial atom. -/
theorem original_beta_average_strict
    (f g : ℝ→ℝ) (F : ContinuousOn f (Icc (0:ℝ) 1)) (G : ContinuousOn g (Icc (0:ℝ) 1))
    (H : ∀ u∈Ioo (0:ℝ) 1,f u<g u) :
    (∫ u in Ioo (0:ℝ) 1,Threshold.betaWeight u*f u) <
      ∫ u in Ioo (0:ℝ) 1,Threshold.betaWeight u*g u := by
  have Id (f : ℝ→ℝ) :
      pulseAverage (fun u=>u * f u) = 1/2*(∫ u in Ioo (0:ℝ) 1,Threshold.betaWeight u*f u) := by
    rw [←integral_const_mul]
    unfold pulseAverage
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u U
    unfold Threshold.betaWeight
    field_simp [(Real.sqrt_pos.2 (sub_pos.2 U.2)).ne']
  have B := pulse_average_strict_mono_open _ _ (continuousOn_id.mul F) (continuousOn_id.mul G)
    (fun u U=>mul_lt_mul_of_pos_left (H u U) U.1)
  change pulseAverage (fun u=>u*f u)<pulseAverage (fun u=>u*g u) at B
  rw [Id f,Id g] at B
  linarith

#print axioms original_pole_cut_identity
#print axioms actual_unpulsed_pair_pole_beta_ratio
#print axioms original_beta_average_strict
end
end SAQG.Full.Dynamics.Section31
