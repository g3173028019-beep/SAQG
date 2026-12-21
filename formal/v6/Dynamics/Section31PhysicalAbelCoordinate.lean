import Dynamics.Section31ActualFirstLip
import Dynamics.Section31AbelPulse
import Dynamics.Section31MatterCurvature
import Dynamics.Section31LoadReadback

/-! Literal source three:compare and the coordinate change in the
independently calibrated three:pulse-value. The load inverse and
projector are calculated from the same measured squared-mass chart. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release SAQG.Release.MeasuredFirstBranch
open SAQG.Release.FirstBandContactMeasure SAQG.Release.MeasuredOpticalFromRegularity
open SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.LowestLoadedRatio
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def physicalLoadInverse (S : SpectralPort ι) (B : BaseFirstTwo S) (y : ℝ) :=
  loadChart S B.first y

def physicalCutProjector (S : SpectralPort ι) (B : BaseFirstTwo S) (y : ℝ) :=
  (chartSlope S B.first y)⁻¹

def physicalPairLiteral (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x s : ℝ) : ℝ :=
  M/(8*Real.pi) * ∫ y in Ioo (lowest S x) (s/4),
    (physicalLoadInverse S B y-x)*physicalCutProjector S B y/matterVelocity s y

theorem actual_first_ratio_is_exact_mass_coordinate
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x d h : ℝ) (hx : 0≤x) (D : 0<d) (H : h∈Ioo (0:ℝ) (lowest S (x+d)-lowest S x))
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    h*firstPairRatio S B x h =
      (physicalLoadInverse S B (lowest S x+h)-x)*physicalCutProjector S B (lowest S x+h) := by
  have L : ContinuousOn (lowest S) (Icc x (x+d)) :=
    (lowest_lip_domain S).continuousOn.mono (fun t T => hx.trans T.1)
  obtain ⟨c,C,E⟩ := intermediate_value_Icc (show x≤x+d by linarith) L
    (show lowest S x+h∈Icc (lowest S x) (lowest S (x+d)) from
      ⟨by linarith [H.1],by linarith [H.2]⟩)
  have X := actual_first_chart_data S B x hx hv hDist
  have Y := actual_first_chart_data S B c (hx.trans C.1) hv hDist
  unfold firstPairRatio physicalLoadInverse physicalCutProjector
  rw [← E,← loadRatio_regular_eq S B.first (lowest S c) (lowest S x)
      (fun i I=>(sub_pos.1 (Y.1 i I)).ne) (fun i I=>(sub_pos.1 (X.1 i I)).ne)
      (by linarith [E,H.1]) Y.2.2.1.ne' X.2.2.1.ne',
    chart_inverts_actual S B x hx hv hDist]
  have B₁ : lowest S c-lowest S x=h := by linarith
  rw [B₁]
  field_simp [H.1.ne']

/-- The actual same physical lower lip is exactly the printed integral
in the measured squared-mass coordinate, not just an onset exponent. -/
theorem original_pair_cut_in_squared_mass_coordinate
    (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b δ s : ℝ) (M0 : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i)
    (hDist : Function.Injective (baseGap S))
    (H : s∈Ioo (4*lowest S x) (firstWindowUpper S B x a b hx)) :
    (-2)*(pairLipValue (clampedRepresentative S x a b) M s ((s-4*lowest S x)/2)).im =
      physicalPairLiteral S B M x s := by
  let m := lowest S x
  let k := s-4*m
  have Mpos : 0<m := by unfold m; rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have S0 : 0<s := by linarith [H.1]
  have K0 : 0<k := sub_pos.2 H.1
  have A : k/4 < lowest S (x+min a b)-m := by
    have T := (H.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    unfold k m
    linarith
  have E := (actual_pair_first_window_lip_profile S B M x a b δ s M0 hx ha hb D G hv hDist H).2
  rw [E]
  change Threshold.firstWindowCut (firstPairRatio S B x) (4*m) M k =_
  unfold Threshold.firstWindowCut physicalPairLiteral
  rw [show 4*m+k=s by unfold k; ring]
  let f := fun y=> (physicalLoadInverse S B y-x)*physicalCutProjector S B y/matterVelocity s y
  have T : (∫ y in Ioo m (s/4),f y)=∫ h in Ioo (0:ℝ) (k/4), f (h+m) := by
    rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le (show m≤s/4 by linarith [H.1]),
      ←intervalIntegral.integral_of_le (show (0:ℝ)≤k/4 by positivity),
      intervalIntegral.integral_comp_add_right,zero_add,show k/4+m=s/4 by unfold k; ring]
  rw [show lowest S x=m from rfl,T]
  rw [show M*Real.sqrt s/(8*Real.pi)=M/(8*Real.pi)*Real.sqrt s by ring,
    mul_assoc,←integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro h Hh
  have R := actual_first_ratio_is_exact_mass_coordinate S B x (min a b) h hx
    (lt_min ha hb) ⟨Hh.1,Hh.2.trans A⟩ hv hDist
  have Q : 0<k-4*h := by linarith [Hh.2]
  have V : matterVelocity s (h+m)=Real.sqrt (k-4*h)/Real.sqrt s := by
    unfold matterVelocity k
    rw [show 1-4*(h+m)/s = ((s-4*m)-4*h)/s by field_simp; ring]
    exact Real.sqrt_div (by linarith : (0:ℝ)≤(s-4*m)-4*h) _
  change Real.sqrt s*(h*firstPairRatio S B x h/Real.sqrt (k-4*h))=f (h+m)
  unfold f
  rw [V,add_comm h m,←R]
  field_simp [(Real.sqrt_pos.2 S0).ne',(Real.sqrt_pos.2 Q).ne']

/-- Exact β(1,1/2) rescaling at a fixed positive invariant s. -/
theorem actual_mass_tail_to_pulse_average (f : ℝ→ℝ) (s m : ℝ)
    (S : 0<s) (M : 4*m<s) :
    (2/(s*matterVelocity s m))*(∫ y in Ioo m (s/4),f y/matterVelocity s y) =
      pulseAverage (fun u=>f (m+(s/4-m)*u)) := by
  let d := s/4-m
  have D : 0<d := by unfold d; linarith
  let F := fun u : ℝ=>m+d*u
  have FJ (u : ℝ) : HasDerivWithinAt F d (Ioo (0:ℝ) 1) u := by
    have J := (((hasDerivAt_id u).const_mul d).const_add m).hasDerivWithinAt (s:=Ioo (0:ℝ) 1)
    simpa only [F,id_eq,mul_one] using J
  have FI : InjOn F (Ioo (0:ℝ) 1) := by
    intro a _ b _ E
    apply (mul_left_cancel₀ D.ne')
    change m+d*a=m+d*b at E
    linarith
  have IMG : F '' Ioo (0:ℝ) 1=Ioo m (s/4) := by
    ext y
    constructor
    · rintro ⟨u,U,rfl⟩
      have J := mul_lt_mul_of_pos_left U.2 D
      exact ⟨by dsimp [F]; linarith [mul_pos D U.1],by dsimp [F,d] at *; linarith⟩
    · intro Y
      have L : 0<(y-m)/d := div_pos (sub_pos.2 Y.1) D
      have R : (y-m)/d<1 := (div_lt_one D).2 (by unfold d; linarith [Y.2])
      exact ⟨(y-m)/d,⟨L,R⟩,by unfold F; field_simp [D.ne']; ring⟩
  have J := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _=>FJ u) FI (fun y=>f y/matterVelocity s y)
  rw [IMG] at J
  rw [J,←integral_const_mul]
  unfold pulseAverage
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u U
  have V := matterVelocity_pos s m S M
  have Q := Real.sqrt_pos.2 (sub_pos.2 U.2)
  have E : matterVelocity s (F u)=matterVelocity s m*Real.sqrt (1-u) := by
    have X : 0≤1-4*m/s := (sub_pos.2 ((div_lt_iff₀ S).2 (by simpa using M))).le
    unfold matterVelocity F d
    rw [show 1-4*(m+(s/4-m)*u)/s=(1-4*m/s)*(1-u) by field_simp; ring,
      Real.sqrt_mul X]
  have W : s*matterVelocity s m^2=4*d := by
    unfold matterVelocity d
    rw [Real.sq_sqrt (sub_nonneg.2 ((div_le_iff₀ S).2 (by simpa using M.le)))]
    field_simp [S.ne']
  change 2/(s*matterVelocity s m)*(|d| • (f (F u)/matterVelocity s (F u))) =
    (2*Real.sqrt (1-u))⁻¹*f (F u)
  rw [abs_of_pos D,smul_eq_mul,E]
  field_simp [S.ne',V.ne',Q.ne']
  linear_combination -f (F u)*W

/-- At the fixed upper square-root edge, actual continuous matrix
readbacks divided by the velocity remain Bochner integrable. This is
a literal reflected-square substitution, not a boundedness premise
on the singular integrand. -/
theorem matter_velocity_weight_integrable
    (f : ℝ→ℝ) (s m : ℝ) (S : 0<s) (M : 4*m<s)
    (F : ContinuousOn f (Icc m (s/4))) :
    IntervalIntegrable (fun y=>f y/matterVelocity s y) volume m (s/4) := by
  let d := Real.sqrt (s/4-m)
  let g := fun v : ℝ=>s/4-v^2
  have H : 0<s/4-m := by linarith
  have D : 0<d := Real.sqrt_pos.2 H
  have DD : d^2=s/4-m := Real.sq_sqrt H.le
  have B : m<s/4 := by linarith
  have IMG : g '' Ioo (0:ℝ) d=Ioo m (s/4) := by
    ext y
    constructor
    · rintro ⟨v,V,rfl⟩
      have N := pow_lt_pow_left₀ V.2 V.1.le (by norm_num : (2:ℕ)≠0)
      exact ⟨by unfold g; linarith, sub_lt_self _ (sq_pos_of_pos V.1)⟩
    · intro Y
      let v := Real.sqrt (s/4-y)
      have P : 0<s/4-y := sub_pos.2 Y.2
      refine ⟨v,⟨Real.sqrt_pos.2 P, Real.sqrt_lt_sqrt P.le (by linarith [Y.1])⟩,?_⟩
      change s/4-(Real.sqrt (s/4-y))^2=y
      rw [Real.sq_sqrt P.le]
      ring
  have Diff (v : ℝ) : HasDerivWithinAt g (-(2*v)) (Ioo (0:ℝ) d) v := by
    have J : HasDerivAt (fun z : ℝ=>z^2) (2*v) v := by
      convert hasDerivAt_pow 2 v using 1
      norm_num
    exact (J.const_sub (s/4)).hasDerivWithinAt
  have Inj : InjOn g (Ioo (0:ℝ) d) := by
    intro a A b B E
    apply (sq_eq_sq₀ A.1.le B.1.le).1
    change s/4-a^2=s/4-b^2 at E
    linarith
  have CV := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun v _=>Diff v) Inj (fun y=>f y/matterVelocity s y)
  rw [IMG] at CV
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le B.le).2
  have I : IntegrableOn (fun y=>f y/matterVelocity s y) (Ioo m (s/4)) :=
    CV.mpr (by
      have Q (v : ℝ) (V : v∈Icc (0:ℝ) d) : g v∈Icc m (s/4) := by
        have P := pow_le_pow_left₀ V.1 V.2 2
        exact ⟨by unfold g; linarith,sub_le_self _ (sq_nonneg _)⟩
      have Hf : IntegrableOn (fun v=>Real.sqrt s*f (g v)) (Ioo (0:ℝ) d) :=
        ((F.comp (by unfold g; fun_prop) Q).const_mul _).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      refine Hf.congr_fun ?_ measurableSet_Ioo
      intro v V
      have E : matterVelocity s (g v)=2*v/Real.sqrt s := by
        have J : 0≤4*v^2 := by positivity
        unfold matterVelocity g
        rw [show 1-4*(s/4-v^2)/s=4*v^2/s by field_simp; ring,
          Real.sqrt_div J s,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),Real.sqrt_sq_eq_abs,
          abs_of_pos V.1]
        norm_num
      change Real.sqrt s*f (g v)=|-(2*v)| • (f (g v)/matterVelocity s (g v))
      rw [E,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) V.1.le),smul_eq_mul]
      field_simp [V.1.ne',(Real.sqrt_pos.2 S).ne'])
  exact I.congr_set_ae Ioo_ae_eq_Ioc.symm

#print axioms actual_first_ratio_is_exact_mass_coordinate
#print axioms original_pair_cut_in_squared_mass_coordinate
#print axioms actual_mass_tail_to_pulse_average
#print axioms matter_velocity_weight_integrable

end
end SAQG.Full.Dynamics.Section31
