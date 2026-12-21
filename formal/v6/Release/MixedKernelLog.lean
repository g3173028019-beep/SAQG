import Dynamics.MixedPairMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! High Euclidean energy of the actual loaded, matched two-propagator
response. The equality uses the measured ordered-pair field and Lebesgue
exposure volume; it establishes no scattering-channel or timelike tail. -/
namespace SAQG.Release.MixedKernelLog
open MeasureTheory Set Filter Matrix SAQG.Quantum SAQG.Full.Dynamics
open scoped Topology Interval Matrix BigOperators ENNReal
noncomputable section

/-- Parameter integral with a fixed positive squared mass in the denominator. -/
def constantResponse (d z : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, (d+parameterFraction u*z)⁻¹

private def logPrimitive (r u : ℝ) : ℝ :=
  (Real.log (r+(2*u-1))-Real.log (r-(2*u-1)))/r

private theorem linear_argument_pos {r u : ℝ} (hr : 1 < r) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < r+(2*u-1) ∧ 0 < r-(2*u-1) :=
  ⟨by linarith [hu.1], by linarith [hu.2]⟩

private theorem logPrimitive_deriv {r u : ℝ} (hr : 1 < r) (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (logPrimitive r) (4/((r+(2*u-1))*(r-(2*u-1)))) u := by
  have hp := linear_argument_pos hr hu
  have hs := ((hasDerivAt_id u).const_mul (2:ℝ)).sub_const 1
  have hl := (hs.const_add r).log hp.1.ne'
  have hg := (hs.const_sub r).log hp.2.ne'
  convert (hl.sub hg).div_const r using 1
  · rfl
  · simp only [id_eq,mul_one]
    field_simp [(show 0 < r by linarith).ne',hp.1.ne',hp.2.ne']
    ring

private theorem parameterFraction_nonneg_on {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ parameterFraction u :=
  mul_nonneg hu.1 (sub_nonneg.mpr hu.2)

private theorem constantResponse_integrable {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) :
    IntervalIntegrable (fun u => (d+parameterFraction u*z)⁻¹) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hc : Continuous (fun u : ℝ => d+(u*(1-u))*z) := by fun_prop
  exact hc.continuousOn.inv₀ (fun u hu =>
    (add_pos_of_pos_of_nonneg hd (mul_nonneg (parameterFraction_nonneg_on hu) hz)).ne')

def rootFactor (d z : ℝ) : ℝ := Real.sqrt (1+4*d/z)

private theorem rootFactor_gt_one {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    1 < rootFactor d z := by
  unfold rootFactor
  apply (Real.lt_sqrt zero_le_one).mpr
  have h : 0 < 4*d/z := by positivity
  linarith

/-- The exact endpoint expression. This is the logarithmic form of the
usual inverse hyperbolic tangent formula, valid for positive d and z. -/
theorem constant_response_exact {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    z*constantResponse d z = 2/rootFactor d z*
      Real.log ((rootFactor d z+1)/(rootFactor d z-1)) := by
  let r := rootFactor d z
  have hr : 1 < r := rootFactor_gt_one hd hz
  have h4 : 0 < 4*d/z := by positivity
  have hsq : r^2 = 1+4*d/z := Real.sq_sqrt (by linarith)
  have hder (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (logPrimitive r) (z*(d+parameterFraction u*z)⁻¹) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have h := logPrimitive_deriv hr hu
    have hpos : 0 < d+parameterFraction u*z :=
      add_pos_of_pos_of_nonneg hd (mul_nonneg (parameterFraction_nonneg_on hu) hz.le)
    have hmul : (r+(2*u-1))*(r-(2*u-1)) = 4*(d+parameterFraction u*z)/z := by
      calc
        _ = r^2-(2*u-1)^2 := by ring
        _ = _ := by
          rw [hsq]
          unfold parameterFraction
          field_simp [hz.ne']
          ring
    rw [hmul] at h
    convert h using 1
    field_simp [hz.ne',hpos.ne']
  have hi := (constantResponse_integrable hd hz.le).const_mul z
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  unfold constantResponse
  rw [← intervalIntegral.integral_const_mul,hFTC]
  have he₁ : logPrimitive r 1 = (Real.log (r+1)-Real.log (r-1))/r := by norm_num [logPrimitive]
  have he₀ : logPrimitive r 0 = (Real.log (r-1)-Real.log (r+1))/r := by norm_num [logPrimitive,sub_eq_add_neg]
  rw [he₁,he₀]
  change (Real.log (r+1)-Real.log (r-1))/r -
    (Real.log (r-1)-Real.log (r+1))/r = 2/r*Real.log ((r+1)/(r-1))
  rw [Real.log_div (by linarith) (by linarith)]
  ring

private theorem rootFactor_tendsto (d : ℝ) : Tendsto (rootFactor d) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=4*d)).div_atTop
    (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop)
  have h' := Real.continuous_sqrt.continuousAt.tendsto.comp (h.const_add 1)
  change Tendsto (fun z : ℝ => Real.sqrt (1+4*d/z)) atTop (𝓝 1)
  simpa [Function.comp_def] using h'

theorem constant_response_log_limit (d : ℝ) (hd : 0 < d) :
    Tendsto (fun z => z*constantResponse d z/Real.log z) atTop (𝓝 2) := by
  let r := rootFactor d
  let E (z : ℝ) := (r z+1)^2/(4*d)
  have hE : Tendsto E atTop (𝓝 (((1:ℝ)+1)^2/(4*d))) :=
    (((rootFactor_tendsto d).add_const 1).pow 2).div_const (4*d)
  have hE₀ : (((1:ℝ)+1)^2/(4*d)) ≠ 0 := (by positivity : 0 < ((1:ℝ)+1)^2/(4*d)).ne'
  have hL := (Real.continuousAt_log hE₀).tendsto.comp hE
  have hsmall := hL.div_atTop Real.tendsto_log_atTop
  have hr := (tendsto_const_nhds (x:=(2:ℝ))).div (rootFactor_tendsto d) one_ne_zero
  have ht := hr.mul (hsmall.const_add 1)
  simp only [div_one,add_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
  have hz₀ : 0 < z := zero_lt_one.trans hz
  have hlog := Real.log_pos hz
  have hr₁ := rootFactor_gt_one hd hz₀
  have hsq : (r z)^2 = 1+4*d/z := Real.sq_sqrt (by positivity)
  have he : (r z+1)/(r z-1) = z*E z := by
    unfold E
    have heq : (r z-1)*(r z+1) = 4*d/z := by
      calc
        _ = (r z)^2-1 := by ring
        _ = _ := by rw [hsq]; ring
    have hEeq : z/(4*d) = ((r z-1)*(r z+1))⁻¹ := by
      rw [heq,inv_div]
    calc
      _ = ((r z-1)*(r z+1))⁻¹*(r z+1)^2 := by
        field_simp [show r z-1 ≠ 0 by linarith, show r z+1 ≠ 0 by linarith]
      _ = _ := by rw [← hEeq]; ring
  have he₀ : 0 < E z := by
    unfold E
    have hp : 0 < r z+1 := by linarith
    positivity
  change (2/r z)*(1+Real.log (E z)/Real.log z) =
    z*constantResponse d z/Real.log z
  rw [constant_response_exact hd hz₀]
  change _ = (2/r z*Real.log ((r z+1)/(r z-1)))/Real.log z
  rw [he,Real.log_mul hz₀.ne' he₀.ne']
  field_simp [hlog.ne']

section Actual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A uniform strictly positive loaded upper mass-square bound on the
whole finite exposure range. The exact trace identity supplies it. -/
def ceilingMass (S : SpectralPort ι) (B : ℝ) : ℝ :=
  1+(∑ i, S.mass i^2)+B

omit [DecidableEq ι] in
private theorem ceilingMass_pos (S : SpectralPort ι) {B : ℝ} (hB : 0 ≤ B) :
    0 < ceilingMass S B := by
  have hsum : 0 ≤ ∑ i, S.mass i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold ceilingMass
  linarith

private theorem trace_loaded (S : SpectralPort ι) (c : ℝ) :
    (loadedSquaredMass S c).trace = (∑ i, S.mass i^2)+c := by
  unfold loadedSquaredMass
  rw [Matrix.trace_add,Matrix.trace_diagonal,Matrix.trace_smul,Matrix.trace_vecMulVec]
  have hh : spectralColumn S ⬝ᵥ spectralColumn S = 1 := by
    unfold dotProduct
    simpa only [pow_two] using spectralColumn_unit S
  rw [hh,smul_eq_mul,mul_one]

theorem loaded_eigenvalue_ceiling (S : SpectralPort ι) {c B : ℝ}
    (hc : 0 ≤ c) (hcB : c ≤ B) (i : ι) :
    (loadedPort S c hc).mass i ≤ ceilingMass S B := by
  let P := loadedPort S c hc
  have hs : (∑ j, P.mass j) = (∑ j, S.mass j^2)+c := by
    change (∑ j, (loaded_posDef S c hc).isHermitian.eigenvalues j) = _
    calc
      _ = (loadedSquaredMass S c).trace := by
        simpa only [RCLike.ofReal_real_eq_id,id_eq] using
          (loaded_posDef S c hc).isHermitian.trace_eq_sum_eigenvalues.symm
      _ = _ := trace_loaded S c
  calc
    _ ≤ ∑ j, P.mass j := Finset.single_le_sum (f:=P.mass)
      (fun j _ => (P.positive j).le) (Finset.mem_univ i)
    _ ≤ _ := by rw [hs]; unfold ceilingMass; linarith

private theorem ordered_weight_sum (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    (∑ ij : ι×ι, loadedPairWeight S c hc ij.1 ij.2) = 1 := by
  simp only [Fintype.sum_prod_type,loadedPairWeight,← Finset.mul_sum,
    (loadedPort S c hc).p_unit,mul_one]

private theorem loaded_parameter_bounds (S : SpectralPort ι) {c δ B u : ℝ}
    (hc : 0 ≤ c) (hcB : c ≤ B) (hg : ∀ i, δ ≤ S.mass i^2)
    (hu : u ∈ Icc (0:ℝ) 1) (i j : ι) :
    δ ≤ pairParameter (loadedPairMass S c hc i) (loadedPairMass S c hc j) u ∧
      pairParameter (loadedPairMass S c hc i) (loadedPairMass S c hc j) u ≤ ceilingMass S B := by
  rw [pairParameter,loadedPairMass_sq,loadedPairMass_sq]
  have hu₀ := hu.1
  have hu₁ := sub_nonneg.mpr hu.2
  have hi := loaded_gap S c δ hc hg i
  have hj := loaded_gap S c δ hc hg j
  have hI := loaded_eigenvalue_ceiling S hc hcB i
  have hJ := loaded_eigenvalue_ceiling S hc hcB j
  constructor
  · unfold mix
    linarith [mul_le_mul_of_nonneg_left hi hu₁,mul_le_mul_of_nonneg_left hj hu₀]
  · unfold mix
    linarith [mul_le_mul_of_nonneg_left hI hu₁,mul_le_mul_of_nonneg_left hJ hu₀]

theorem loaded_response_sandwich (S : SpectralPort ι) {c δ B z : ℝ}
    (hc : 0 ≤ c) (hcB : c ≤ B) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    constantResponse (ceilingMass S B) z ≤ (loadedFixedMeasure S c δ hc hd hg).response z ∧
      (loadedFixedMeasure S c δ hc hd hg).response z ≤ constantResponse δ z := by
  let L (ij : ι×ι) (u : ℝ) := pairParameter (loadedPairMass S c hc ij.1) (loadedPairMass S c hc ij.2) u
  let W (ij : ι×ι) := loadedPairWeight S c hc ij.1 ij.2
  let A (ij : ι×ι) := ∫ u in (0:ℝ)..1, (L ij u+parameterFraction u*z)⁻¹
  have hU := ceilingMass_pos S (hc.trans hcB)
  have hW (ij : ι×ι) : 0 ≤ W ij := loadedPairWeight_nonneg S c hc _ _
  have ht (ij : ι×ι) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < L ij u+parameterFraction u*z :=
    add_pos_of_pos_of_nonneg
      (hd.trans_le (loaded_parameter_bounds S hc hcB hg hu ij.1 ij.2).1)
      (mul_nonneg (parameterFraction_nonneg_on hu) hz)
  have hI (ij : ι×ι) : IntervalIntegrable (fun u => (L ij u+parameterFraction u*z)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have hc' : Continuous (fun u : ℝ =>
        ((1-u)*(loadedPairMass S c hc ij.1)^2+u*(loadedPairMass S c hc ij.2)^2)+
          (u*(1-u))*z) := by fun_prop
    exact hc'.continuousOn.inv₀ (fun u hu => (ht ij u hu).ne')
  have hLow (ij : ι×ι) : constantResponse (ceilingMass S B) z ≤ A ij := by
    apply intervalIntegral.integral_mono_on zero_le_one (constantResponse_integrable hU hz) (hI ij)
    intro u hu
    exact inv_anti₀ (ht ij u hu)
      (add_le_add (loaded_parameter_bounds S hc hcB hg hu ij.1 ij.2).2 le_rfl)
  have hUp (ij : ι×ι) : A ij ≤ constantResponse δ z := by
    apply intervalIntegral.integral_mono_on zero_le_one (hI ij) (constantResponse_integrable hd hz)
    intro u hu
    exact inv_anti₀ (add_pos_of_pos_of_nonneg hd (mul_nonneg (parameterFraction_nonneg_on hu) hz))
      (add_le_add (loaded_parameter_bounds S hc hcB hg hu ij.1 ij.2).1 le_rfl)
  have hw : ∑ ij, W ij = 1 := ordered_weight_sum S c hc
  rw [loadedFixed_response S c δ z hc hd hg hz]
  change _ ≤ ∑ ij, W ij*A ij ∧ (∑ ij, W ij*A ij) ≤ _
  constructor
  · calc
      _ = ∑ ij, W ij*constantResponse (ceilingMass S B) z := by rw [← Finset.sum_mul,hw,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun ij _ => mul_le_mul_of_nonneg_left (hLow ij) (hW ij))
  · calc
      _ ≤ ∑ ij, W ij*constantResponse δ z := Finset.sum_le_sum (fun ij _ =>
        mul_le_mul_of_nonneg_left (hUp ij) (hW ij))
      _ = _ := by rw [← Finset.sum_mul,hw,one_mul]

private theorem exposure_volume_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (exposureMeasure a b).real univ = a*b := by
  unfold Measure.real exposureMeasure
  rw [← univ_prod_univ, Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]

/-- Uniform enclosure for the actual rectangle with the true kinetic
normalization. The width factors are exactly its Lebesgue volume a*b. -/
theorem physical_kernel_sandwich (S : SpectralPort ι) (M x a b δ z : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    let C := M/(32*Real.pi^2)
    let U := ceilingMass S (x+a+b)
    (C*a*b)*(z*constantResponse U z) ≤ pairKernelZ S.dynamics M x a b z ∧
      pairKernelZ S.dynamics M x a b z ≤ (C*a*b)*(z*constantResponse δ z) := by
  dsimp only
  let C := M/(32*Real.pi^2)
  let U := ceilingMass S (x+a+b)
  let F := loadedExposureResponse S x δ z hd hg
  let μ := exposureMeasure a b
  have hμ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  have hI : Integrable F μ := loaded_exposure_response_integrable S x a b δ z hx hd hg hz
  have hAE : ∀ᵐ q ∂μ, constantResponse U z ≤ F q ∧ F q ≤ constantResponse δ z := by
    filter_upwards [exposure_support_inner a b] with q hq
    have hc : 0 ≤ x+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
    have hB : x+q.1+q.2 ≤ x+a+b := by linarith [hq.1.2,hq.2.2]
    unfold F loadedExposureResponse
    rw [dite_eq_left hc]
    exact loaded_response_sandwich S hc hB hd hg hz
  have h₁ := integral_mono_ae (integrable_const (constantResponse U z)) hI
    (hAE.mono fun _ h => h.1)
  have h₂ := integral_mono_ae hI (integrable_const (constantResponse δ z))
    (hAE.mono fun _ h => h.2)
  have hvol : μ.real univ = a*b := exposure_volume_real ha hb
  rw [integral_const,hvol,smul_eq_mul] at h₁ h₂
  have hC : 0 ≤ C := by unfold C; positivity
  rw [loaded_exposure_response S M x a b δ z hx hd hg hz]
  change (C*a*b)*(z*constantResponse U z) ≤ z*C*(∫ q, F q ∂μ) ∧
    z*C*(∫ q, F q ∂μ) ≤ (C*a*b)*(z*constantResponse δ z)
  constructor
  · calc
      _ = (z*C)*((a*b)*constantResponse U z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hz hC)
  · calc
      _ ≤ (z*C)*((a*b)*constantResponse δ z) := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hz hC)
      _ = _ := by ring

/-- The actual moving-support K/log limit, not the different diagonal trace
comparison and not an asserted asymptotic of its timelike density. -/
theorem physical_pair_log_coefficient (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    Tendsto (fun z => pairKernelZ S.dynamics M x a b z/Real.log z) atTop
      (𝓝 (M*a*b/(16*Real.pi^2))) := by
  let C := (M/(32*Real.pi^2))*a*b
  let U := ceilingMass S (x+a+b)
  have hU : 0 < U := ceilingMass_pos S (by positivity)
  have hL := (constant_response_log_limit U hU).const_mul C
  have hR := (constant_response_log_limit δ hd).const_mul C
  have he : C*2 = M*a*b/(16*Real.pi^2) := by
    unfold C
    field_simp [Real.pi_ne_zero]
    ring
  rw [he] at hL hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hR
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
    have hp := Real.log_pos hz
    have hs := (physical_kernel_sandwich S M x a b δ z hM hx ha hb hd hg (by linarith)).1
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs hp.le
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
    have hp := Real.log_pos hz
    have hs := (physical_kernel_sandwich S M x a b δ z hM hx ha hb hd hg (by linarith)).2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs hp.le

/-- The reference scale used by the vacuum trace is arbitrary and does not
change the verified coefficient. -/
theorem physical_pair_log_coefficient_scaled (S : SpectralPort ι) (M x a b δ m : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hm : 0 < m) :
    Tendsto (fun z => pairKernelZ S.dynamics M x a b z/Real.log (z/m)) atTop
      (𝓝 (M*a*b/(16*Real.pi^2))) := by
  have hL : Tendsto (fun z : ℝ => Real.log (z/m)/Real.log z) atTop (𝓝 1) := by
    have hc := (tendsto_const_nhds (x:=Real.log m)).div_atTop Real.tendsto_log_atTop
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hc
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
    have hz₀ : 0 < z := zero_lt_one.trans hz
    rw [Real.log_div hz₀.ne' hm.ne',sub_div,div_self (Real.log_pos hz).ne']
  have h := (physical_pair_log_coefficient S M x a b δ hM hx ha hb hd hg).div hL one_ne_zero
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (max (1:ℝ) m)] with z hz
  have hz₁ : 1 < z := (le_max_left _ _).trans_lt hz
  have hmz : m < z := (le_max_right _ _).trans_lt hz
  have hn := (Real.log_pos ((one_lt_div hm).mpr hmz)).ne'
  change (pairKernelZ S.dynamics M x a b z/Real.log z)/
      (Real.log (z/m)/Real.log z) = pairKernelZ S.dynamics M x a b z/Real.log (z/m)
  field_simp [(Real.log_pos hz₁).ne',hn]

end Actual

#print axioms constant_response_exact
#print axioms constant_response_log_limit
#print axioms loaded_eigenvalue_ceiling
#print axioms loaded_response_sandwich
#print axioms physical_kernel_sandwich
#print axioms physical_pair_log_coefficient
#print axioms physical_pair_log_coefficient_scaled

end
end SAQG.Release.MixedKernelLog
