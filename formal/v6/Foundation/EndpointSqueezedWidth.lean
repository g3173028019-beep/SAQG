import Foundation.CanonicalContact
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

/-! The indicated pure squeezed preparation is a literal normalized
vector of the existing center plane. Its relative coordinate is the
rotated center momentum on the actual smooth Gaussian; its width is
computed as a Hilbert-space variance rather than postulated. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1700000
namespace SAQG.Foundation.EndpointSqueezedWidth
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal
open AreaHilbert LogPolar GaussianContact PlanarResolvent CanonicalContact PlanarFourier MarginalSpectrum

noncomputable section

def widthVariance (w : ℝ) : ℝ≥0 := ⟨w^2,sq_nonneg w⟩

private theorem widthVariance_ne_zero {w : ℝ} (hw : 0<w) : widthVariance w≠0 := by
  intro h
  have hk : w^2=0 := congrArg (fun a : ℝ≥0=>(a:ℝ)) h
  exact (pow_ne_zero _ hw.ne') hk

theorem planarPacket_sq_gaussian_product (w : ℝ) (p : ℝ×ℝ) :
    packet 0 0 w p^2=gaussianPDFReal 0 (widthVariance w) p.1*
      gaussianPDFReal 0 (widthVariance w) p.2 := by
  unfold packet gaussianPDFReal
  change (((Real.sqrt (2*Real.pi*w^2))⁻¹)*
      Real.exp (-((p.1-0)^2+(p.2-0)^2)/(4*w^2)))^2=_
  simp only [sub_zero,show ((widthVariance w : ℝ≥0):ℝ)=w^2 from rfl,mul_pow]
  have E : Real.exp (-(p.1^2+p.2^2)/(4*w^2))^2 =
      Real.exp (-(p.1^2)/(2*w^2))*Real.exp (-(p.2^2)/(2*w^2)) := by
    rw [pow_two,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [E]
  ring

theorem planarPacket_one_axis_second_moment {w : ℝ} (hw : 0<w) (axis : Bool) :
    (∫ p : ℝ×ℝ,(if axis then p.1 else p.2)^2*packet 0 0 w p^2)=w^2 := by
  let v := widthVariance w
  let g := gaussianPDFReal 0 v
  have hz : v≠0 := widthVariance_ne_zero hw
  have gn : (∫ x,g x)=1 := integral_gaussianPDFReal_eq_one 0 hz
  have gv : (∫ x,x^2*g x)=w^2 := by
    have H := variance_fun_id_gaussianReal (μ:=0) (v:=v)
    rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at H
    simp only [sub_zero] at H
    rw [integral_gaussianReal_eq_integral_smul hz] at H
    change (∫ x,g x*x^2)=w^2 at H
    simpa only [mul_comm] using H
  simp_rw [planarPacket_sq_gaussian_product]
  cases axis
  · change (∫ p : ℝ×ℝ,p.2^2*(g p.1*g p.2))=_
    calc
      _ = ∫ p : ℝ×ℝ,g p.1*(fun y=>y^2*g y) p.2 := by
        apply integral_congr_ae
        exact ae_of_all _ (fun p=>by dsimp only; ring)
      _ = _ := by
        change (∫ p : ℝ×ℝ,g p.1*(fun y : ℝ=>y^2*g y) p.2 ∂((volume : Measure ℝ).prod volume))=w^2
        rw [integral_prod_mul (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) g (fun y : ℝ=>y^2*g y),gn,gv,one_mul]
  · change (∫ p : ℝ×ℝ,p.1^2*(g p.1*g p.2))=_
    calc
      _ = ∫ p : ℝ×ℝ,(fun x=>x^2*g x) p.1*g p.2 := by
        apply integral_congr_ae
        exact ae_of_all _ (fun p=>by dsimp only; ring)
      _ = _ := by
        change (∫ p : ℝ×ℝ,(fun x : ℝ=>x^2*g x) p.1*g p.2 ∂((volume : Measure ℝ).prod volume))=w^2
        rw [integral_prod_mul (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) (fun x : ℝ=>x^2*g x) g,gn,gv,mul_one]

theorem planarPacket_one_axis_first_moment {w : ℝ} (hw : 0<w) (axis : Bool) :
    (∫ p : ℝ×ℝ,(if axis then p.1 else p.2)*packet 0 0 w p^2)=0 := by
  let v := widthVariance w
  let g := gaussianPDFReal 0 v
  have hz : v≠0 := widthVariance_ne_zero hw
  have gn : (∫ x,g x)=1 := integral_gaussianPDFReal_eq_one 0 hz
  have gm : (∫ x,x*g x)=0 := by
    have H := integral_id_gaussianReal (μ:=0) (v:=v)
    rw [integral_gaussianReal_eq_integral_smul hz] at H
    simpa [smul_eq_mul,mul_comm,g] using H
  simp_rw [planarPacket_sq_gaussian_product]
  cases axis
  · change (∫ p : ℝ×ℝ,p.2*(g p.1*g p.2))=_
    calc
      _ = ∫ p : ℝ×ℝ,g p.1*(fun y=>y*g y) p.2 := by
        apply integral_congr_ae
        exact ae_of_all _ (fun p=>by dsimp only; ring)
      _ = _ := by
        change (∫ p : ℝ×ℝ,g p.1*(fun y : ℝ=>y*g y) p.2 ∂((volume : Measure ℝ).prod volume))=0
        rw [integral_prod_mul (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) g (fun y : ℝ=>y*g y),gn,gm,mul_zero]
  · change (∫ p : ℝ×ℝ,p.1*(g p.1*g p.2))=_
    calc
      _ = ∫ p : ℝ×ℝ,(fun x=>x*g x) p.1*g p.2 := by
        apply integral_congr_ae
        exact ae_of_all _ (fun p=>by dsimp only; ring)
      _ = _ := by
        change (∫ p : ℝ×ℝ,(fun x : ℝ=>x*g x) p.1*g p.2 ∂((volume : Measure ℝ).prod volume))=0
        rw [integral_prod_mul (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)) (fun x : ℝ=>x*g x) g,gn,gm,zero_mul]

/-- Axis=true uses ∂/∂C₁, axis=false uses ∂/∂C₂. -/
def packetPartial (w : ℝ) (axis : Bool) (p : ℝ×ℝ) : ℝ :=
  deriv (fun t=>packet 0 0 w (if axis then (p.1+t,p.2) else (p.1,p.2+t))) 0

theorem planarPacket_partial_exact (w : ℝ) (axis : Bool) (p : ℝ×ℝ) :
    packetPartial w axis p=-(if axis then p.1 else p.2)/(2*w^2)*packet 0 0 w p := by
  let b : ℝ := (Real.sqrt (2*Real.pi*w^2))⁻¹
  let q := if axis then p.1 else p.2
  let r := if axis then p.2 else p.1
  let g := fun t : ℝ=>-((q+t)^2+r^2)/(4*w^2)
  have G : HasDerivAt g (-(2*q)/(4*w^2)) 0 := by
    have hq := ((hasDerivAt_id (0:ℝ)).const_add q).pow 2
    simpa [g] using ((hq.add_const (r^2)).neg.div_const (4*w^2))
  have L := G.exp.const_mul b
  have E : (fun t=>packet 0 0 w (if axis then (p.1+t,p.2) else (p.1,p.2+t)))=(fun t=>b*Real.exp (g t)) := by
    funext t
    unfold packet
    cases axis
    · simp [g,q,r,b,add_comm]
    · simp [g,q,r,b]
  unfold packetPartial
  rw [E,L.deriv]
  cases axis <;> simp [g,q,r,b,packet,add_comm] <;> ring

/-- The signs of the rotated relative coordinate, Y=(θ/ℏ)εᵀΠ.
Index false is Y₁=+iθ∂C₂; index true is Y₂=−iθ∂C₁. -/
def preparedRelativeAction (θ w : ℝ) (axis : Bool) (p : ℝ×ℝ) : ℂ :=
  (if axis then -Complex.I else Complex.I) * (θ : ℂ) * (packetPartial w axis p : ℂ)

theorem preparedRelativeAction_sq (θ w : ℝ) (axis : Bool) (p : ℝ×ℝ) :
    ‖preparedRelativeAction θ w axis p‖^2 =
      (θ^2/(4*w^4))*((if axis then p.1 else p.2)^2*packet 0 0 w p^2) := by
  have hs : ‖(if axis then -Complex.I else Complex.I)‖=1 := by cases axis <;> simp
  unfold preparedRelativeAction
  rw [norm_mul,norm_mul,hs,one_mul,mul_pow]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [planarPacket_partial_exact,mul_pow,div_pow,neg_sq]
  ring

theorem actual_relative_action_has_printed_second_moment (θ : ℝ) {w : ℝ} (hw : 0<w) (axis : Bool) :
    (∫ p, ‖preparedRelativeAction θ w axis p‖^2)=θ^2/(4*w^2) := by
  simp_rw [preparedRelativeAction_sq]
  rw [integral_const_mul,planarPacket_one_axis_second_moment hw axis]
  field_simp [hw.ne']

theorem actual_relative_action_memLp (θ : ℝ) (hθ : 0<θ) {w : ℝ} (hw : 0<w) (axis : Bool) :
    MemLp (preparedRelativeAction θ w axis) 2 (volume : Measure (ℝ×ℝ)) := by
  have M : AEStronglyMeasurable (preparedRelativeAction θ w axis) volume := by
    change AEStronglyMeasurable
      (fun p=>(if axis then -Complex.I else Complex.I)*(θ:ℂ)*(packetPartial w axis p:ℂ)) volume
    simp_rw [planarPacket_partial_exact]
    have C : Measurable (packet 0 0 w) := by unfold packet; fun_prop
    have X : Measurable (fun p : ℝ×ℝ=>if axis then p.1 else p.2) := by
      cases axis
      · exact measurable_snd
      · exact measurable_fst
    have U := Complex.continuous_ofReal.measurable.comp ((X.neg.div_const (2*w^2)).mul C)
    exact (measurable_const.mul U).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm M).2
  refine Integrable.of_integral_ne_zero ?_
  rw [actual_relative_action_has_printed_second_moment θ hw axis]
  positivity

def actualPreparedRelativeVector (θ : ℝ) (hθ : 0<θ) {w : ℝ} (hw : 0<w)
    (axis : Bool) : PlanarL2 :=
  (actual_relative_action_memLp θ hθ hw axis).toLp (preparedRelativeAction θ w axis)

theorem actual_prepared_relative_vector_norm_sq (θ : ℝ) (hθ : 0<θ) {w : ℝ} (hw : 0<w)
    (axis : Bool) :
    ‖actualPreparedRelativeVector θ hθ hw axis‖^2=θ^2/(4*w^2) := by
  rw [FibreHilbert.lp_norm_sq,←actual_relative_action_has_printed_second_moment θ hw axis]
  apply integral_congr_ae
  filter_upwards [(actual_relative_action_memLp θ hθ hw axis).coeFn_toLp] with p h
  change ‖(actual_relative_action_memLp θ hθ hw axis).toLp _ p‖^2=_
  rw [h]

theorem actual_prepared_relative_expectation_zero (θ : ℝ) (hθ : 0<θ)
    {w : ℝ} (hw : 0<w) (axis : Bool) :
    inner ℂ (planarPrepared hw 0 0) (actualPreparedRelativeVector θ hθ hw axis)=0 := by
  let k : ℂ := (if axis then -Complex.I else Complex.I)*(θ:ℂ)*((-(1:ℝ)/(2*w^2):ℝ):ℂ)
  let u : ℝ×ℝ→ℝ := fun p=>(if axis then p.1 else p.2)*packet 0 0 w p^2
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ p, k*(u p:ℂ) := by
      apply integral_congr_ae
      filter_upwards [(complexGaussian_memLp hw 0 0).coeFn_toLp,
        (actual_relative_action_memLp θ hθ hw axis).coeFn_toLp] with p hg hy
      change (planarPrepared hw 0 0) p=(packet 0 0 w p:ℂ) at hg
      change (actualPreparedRelativeVector θ hθ hw axis) p=preparedRelativeAction θ w axis p at hy
      rw [hg,hy,RCLike.inner_apply']
      change star ((packet 0 0 w p:ℝ):ℂ)*preparedRelativeAction θ w axis p=k*(u p:ℂ)
      rw [preparedRelativeAction,planarPacket_partial_exact]
      simp only [k,u,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,
        Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one,
        Complex.ofReal_ofNat,neg_div,mul_div_assoc]
      ring
    _ = 0 := by
      rw [integral_const_mul,integral_complex_ofReal]
      change k*((∫ p,(if axis then p.1 else p.2)*packet 0 0 w p^2):ℝ)=0
      rw [planarPacket_one_axis_first_moment hw axis]
      simp

def squeezeCentreWidth (θ η : ℝ) : ℝ := Real.sqrt θ * Real.exp η/2

theorem squeezeCentreWidth_pos {θ : ℝ} (hθ : 0<θ) (η : ℝ) :
    0<squeezeCentreWidth θ η := by unfold squeezeCentreWidth; positivity

theorem original_prepared_squeeze_relative_width (θ : ℝ) (hθ : 0<θ) (η : ℝ) (axis : Bool) :
    ‖actualPreparedRelativeVector θ hθ (squeezeCentreWidth_pos hθ η) axis‖^2=θ*Real.exp (-2*η) := by
  rw [actual_prepared_relative_vector_norm_sq]
  have hW : 4*(squeezeCentreWidth θ η)^2=θ*(Real.exp η)^2 := by
    unfold squeezeCentreWidth
    rw [div_pow,mul_pow,Real.sq_sqrt hθ.le]
    ring
  rw [hW,show -2*η=-(η+η) by ring,Real.exp_neg,Real.exp_add,←pow_two]
  field_simp [hθ.ne',Real.exp_ne_zero]

theorem original_squeeze_is_normalized_and_centered (θ : ℝ) (hθ : 0<θ)
    (η : ℝ) (axis : Bool) :
    let hw := squeezeCentreWidth_pos hθ η
    let Ω := planarPrepared hw 0 0
    let YΩ := actualPreparedRelativeVector θ hθ hw axis
    ‖Ω‖^2=1 ∧ inner ℂ Ω YΩ=0 ∧
      ‖YΩ-(inner ℂ Ω YΩ) • Ω‖^2=θ*Real.exp (-2*η) := by
  let hw := squeezeCentreWidth_pos hθ η
  let Ω := planarPrepared hw 0 0
  let YΩ := actualPreparedRelativeVector θ hθ hw axis
  have z : inner ℂ Ω YΩ=0 := actual_prepared_relative_expectation_zero θ hθ hw axis
  refine ⟨?_,z,?_⟩
  · change ‖Ω‖^2=1
    rw [FibreHilbert.lp_norm_sq,←packet_normalized hw 0 0]
    apply integral_congr_ae
    filter_upwards [(complexGaussian_memLp hw 0 0).coeFn_toLp] with p h
    change Ω p=(packet 0 0 _ p:ℂ) at h
    rw [h,Complex.norm_real,Real.norm_of_nonneg (by unfold packet; positivity)]
  · change ‖YΩ-(inner ℂ Ω YΩ) • Ω‖^2=_
    rw [z,zero_smul,sub_zero]
    exact original_prepared_squeeze_relative_width θ hθ η axis

#print axioms planarPacket_sq_gaussian_product
#print axioms planarPacket_partial_exact
#print axioms actual_relative_action_memLp
#print axioms actual_prepared_relative_expectation_zero
#print axioms original_prepared_squeeze_relative_width
#print axioms original_squeeze_is_normalized_and_centered
end
end SAQG.Foundation.EndpointSqueezedWidth
