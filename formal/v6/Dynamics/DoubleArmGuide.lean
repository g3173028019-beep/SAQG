import Dynamics.DoubleArmSpinCoordinates
import Dynamics.OrderExposureCDFMoments
import Dynamics.OrderPoleExposure

/-! §22 conserved two-arm guide work and coherent exchange envelope.
The spectral mass is the measured guide CDF plus the original two
station increments, not a fitted shift or prescribed probability
law. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open scoped ENNReal
namespace SAQG.Full.Dynamics.DoubleArm

abbrev GuideSupport := Support ℝ

def doubleGuideMeasure (P : GuideSupport) (a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) : Measure ℝ :=
  ((exposureMeasure a b).prod (guideCDF P d hd hg).measure).map
    (fun p : (ℝ×ℝ)×ℝ => p.1.1+p.1.2+p.2)

private theorem guideFloor_from_transport (P : GuideSupport) (d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    ∀ᵐ y ∂(guideCDF P d hd hg).measure, d≤y := by
  have h' := compressedPort_bound P 0 0 d le_rfl le_rfl hd hg
  have hp : 0<portResponse P 0 := by simpa [compressedPort] using h'.1
  have hU : portResponse P 0 ≤ d⁻¹ := by simpa [compressedPort] using h'.2
  have hF : d≤guideF P 0 := by
    rw [guideF_matches P 0 le_rfl]
    simpa using inv_anti₀ hp hU
  have hy : ∀ᵐ y ∂(guideCDF P d hd hg).measure, guideF P 0≤y := by
    rw [ae_iff]
    simp only [not_le]
    change (guideCDF P d hd hg).measure (Iio (guideF P 0))=0
    exact guide_measure_open_below P d hd hg
  exact hy.mono (fun _ h => hF.trans h)

theorem doubleGuideMeasure_finite (P : GuideSupport) (a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) : IsFiniteMeasure (doubleGuideMeasure P a b d hd hg) := by
  let μ := exposureMeasure a b
  let ν := (guideCDF P d hd hg).measure
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P d hd hg⟩
  exact Measure.isFiniteMeasure_map (μ.prod ν) _

theorem doubleGuideMeasure_gap (P : GuideSupport) (a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) : ∀ᵐ y ∂doubleGuideMeasure P a b d hd hg, d≤y := by
  let f := fun p : (ℝ×ℝ)×ℝ => p.1.1+p.1.2+p.2
  let μ := exposureMeasure a b
  let ν := (guideCDF P d hd hg).measure
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P d hd hg⟩
  have hf : Measurable f := by unfold f; fun_prop
  change ∀ᵐ y ∂(μ.prod ν).map f, d≤y
  have hI : MeasurableSet {y : ℝ | d≤y} := measurableSet_Ici
  refine (ae_map_iff hf.aemeasurable hI).2 ?_
  refine (Measure.ae_prod_iff_ae_ae (hf measurableSet_Ici)).2 ?_
  filter_upwards [exposure_support_inner a b] with q hq
  filter_upwards [guideFloor_from_transport P d hd hg] with y hy
  change d≤q.1+q.2+y
  linarith [hq.1.1,hq.2.1]

theorem doubleGuideMeasure_ne_zero (P : GuideSupport) (a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) (ha : 0<a) (hb : 0<b) :
    doubleGuideMeasure P a b d hd hg≠0 := by
  let f := fun p : (ℝ×ℝ)×ℝ => p.1.1+p.1.2+p.2
  let μ := exposureMeasure a b
  let ν := (guideCDF P d hd hg).measure
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P d hd hg⟩
  have hf : Measurable f := by unfold f; fun_prop
  apply Measure.measure_univ_pos.1
  change 0<((μ.prod ν).map f) univ
  have hν : ν univ=1 := measure_univ
  rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,← univ_prod_univ,Measure.prod_prod,hν,mul_one]
  exact Measure.measure_univ_pos.2 (physicalExposureMeasure_ne_zero a b ha hb)

private theorem guide_inverse_integrable (lm : Measure ℝ) [IsFiniteMeasure lm]
    (x d : ℝ) (hd : 0<d) (hx : 0≤x) (hg : ∀ᵐ y ∂lm, d≤y) :
    Integrable (fun y => (x+y)⁻¹) lm := by
  refine (integrable_const d⁻¹).mono' (by fun_prop) ?_
  filter_upwards [hg] with y hy
  have h : d≤x+y := by linarith
  rw [Real.norm_of_nonneg (inv_nonneg.2 (hd.le.trans h))]
  exact inv_anti₀ hd h

theorem measured_split_guide_transform (P : GuideSupport) (x a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) :
    8*Real.pi*guideWorkJ P x a b = ∫ y, (x+y)⁻¹ ∂doubleGuideMeasure P a b d hd hg := by
  let μ := exposureMeasure a b
  let ν := (guideCDF P d hd hg).measure
  let f := fun p : (ℝ×ℝ)×ℝ => p.1.1+p.1.2+p.2
  let _ : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let _ : IsProbabilityMeasure ν := ⟨guide_measure_unit P d hd hg⟩
  let lm := doubleGuideMeasure P a b d hd hg
  let _ : IsFiniteMeasure lm := doubleGuideMeasure_finite P a b d hd hg
  have hf : Measurable f := by unfold f; fun_prop
  have hG : Measurable (fun y : ℝ => (x+y)⁻¹) := by fun_prop
  have hI : Integrable (fun p => (x+f p)⁻¹) (μ.prod ν) :=
    (guide_inverse_integrable lm x d hd hx (doubleGuideMeasure_gap P a b d hd hg)).comp_measurable hf
  rw [static_guide_full_stieltjes P x a b d hx ha hb hd hg]
  change _ = (∫ y, (x+y)⁻¹ ∂(μ.prod ν).map f)
  rw [integral_map hf.aemeasurable hG.aestronglyMeasurable,integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with q
  apply integral_congr_ae
  filter_upwards with y
  unfold f
  ring_nf

private theorem split_denominators (X y z : ℝ) (hX : 0<X) (hy : 0<y) (hz : |z|≤1) :
    y≤y+X+X*z ∧ y≤y+X-X*z := by
  have h₁ := mul_le_mul_of_nonneg_left ((neg_le_abs z).trans hz) hX.le
  have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self z).trans hz) hX.le
  constructor <;> linarith

def splitScalar (X y z : ℝ) : ℝ :=
  ((y+X+X*z)⁻¹+(y+X-X*z)⁻¹)/2

def splitEvenCoefficient (X y : ℝ) : ℝ := X^2/(y+X)^3

theorem conserved_scalar_split_identity (X y z : ℝ) (hX : 0<X) (hy : 0<y) (hz : |z|≤1) :
    splitScalar X y z-(y+X)⁻¹ =
      X^2*z^2/((y+X)*((y+X+X*z)*(y+X-X*z))) ∧
    (y+X)⁻¹-(1-z^2)*splitScalar X y z =
      z^2*(y*(y+2*X))/((y+X)*((y+X+X*z)*(y+X-X*z))) := by
  obtain ⟨hp,hm⟩ := split_denominators X y z hX hy hz
  have hp' := hy.trans_le hp
  have hm' := hy.trans_le hm
  have hc : 0<y+X := by positivity
  unfold splitScalar
  constructor <;> field_simp [hp'.ne',hm'.ne',hc.ne'] <;> ring

theorem conserved_scalar_split_bounds (X y z d : ℝ) (hX : 0<X) (hd : 0<d) (hy : d≤y) (hz : |z|≤1) :
    splitEvenCoefficient X y*z^2≤splitScalar X y z-(y+X)⁻¹ ∧
    splitScalar X y z-(y+X)⁻¹≤X^2*z^2/d^3 ∧
    0≤(y+X)⁻¹-(1-z^2)*splitScalar X y z ∧
    (z≠0 → 0<(y+X)⁻¹-(1-z^2)*splitScalar X y z) := by
  have hy' := hd.trans_le hy
  obtain ⟨hp,hm⟩ := split_denominators X y z hX hy' hz
  have hA : 0<y+X := by positivity
  have hB := hy'.trans_le hp
  have hC := hy'.trans_le hm
  let D := (y+X)*((y+X+X*z)*(y+X-X*z))
  have hD : 0<D := mul_pos hA (mul_pos hB hC)
  have hD₁ : D≤(y+X)^3 := by
    unfold D
    rw [show (y+X+X*z)*(y+X-X*z)=(y+X)^2-(X*z)^2 by ring,
      show (y+X)^3=(y+X)*(y+X)^2 by ring]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hA.le
  have hD₂ : d^3≤D := by
    unfold D
    rw [show d^3=d*(d*d) by ring]
    exact mul_le_mul (by linarith) (mul_le_mul (hy.trans hp) (hy.trans hm) hd.le hB.le)
      (mul_nonneg hd.le hd.le) hA.le
  have hEq := conserved_scalar_split_identity X y z hX hy' hz
  rw [hEq.1,hEq.2]
  have hN : 0≤X^2*z^2 := by positivity
  refine ⟨?_,div_le_div_of_nonneg_left hN (pow_pos hd _) hD₂,by positivity,?_⟩
  · unfold splitEvenCoefficient
    rw [show X^2/(y+X)^3*z^2=(X^2*z^2)/(y+X)^3 by ring]
    exact div_le_div_of_nonneg_left hN hD hD₁
  · intro hn
    exact div_pos (mul_pos (sq_pos_of_ne_zero hn) (mul_pos hy' (by linarith))) hD

def quietQuadratic (P : GuideSupport) (X a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) : ℝ :=
  (∫ y, splitEvenCoefficient X y ∂doubleGuideMeasure P a b d hd hg)/(8*Real.pi)

theorem actual_split_guide_and_reserve (P : GuideSupport) (X a b d z : ℝ)
    (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) (hz : |z|≤1) :
    let B := quietQuadratic P X a b d hd hg
    let J := guideWorkJ P X a b
    let J' := splitWork P X a b z
    let lm := doubleGuideMeasure P a b d hd hg
    0<B ∧ B*z^2≤J'-J ∧
      J'-J≤(X^2*z^2/d^3)*lm.real univ/(8*Real.pi) ∧
      0≤J-(1-z^2)*J' ∧ (z≠0 → 0<J-(1-z^2)*J') := by
  intro B J J' lm
  let _ : IsFiniteMeasure lm := doubleGuideMeasure_finite P a b d hd hg
  have hGap := doubleGuideMeasure_gap P a b d hd hg
  have hm := doubleGuideMeasure_ne_zero P a b d hd hg ha hb
  have hh := split_denominators X d z hX hd hz
  have hX₁ : 0≤X+X*z := by linarith [hh.1]
  have hX₂ : 0≤X-X*z := by linarith [hh.2]
  let q := fun y => (y+X)⁻¹
  let A := fun y => splitScalar X y z
  let C := fun y => splitEvenCoefficient X y
  have hq : Integrable q lm := by simpa only [q,add_comm] using guide_inverse_integrable lm X d hd hX.le hGap
  have hp := guide_inverse_integrable lm (X+X*z) d hd hX₁ hGap
  have hr := guide_inverse_integrable lm (X-X*z) d hd hX₂ hGap
  have hA : Integrable A lm := by
    have H := (hp.add hr).div_const 2
    convert H using 1
    funext y
    unfold A splitScalar
    simp only [Pi.add_apply]
    ring_nf
  have hCMeas : Measurable C := by unfold C splitEvenCoefficient; fun_prop
  have hC : Integrable C lm := by
    refine (integrable_const (X^2/d^3)).mono' hCMeas.aestronglyMeasurable ?_
    filter_upwards [hGap] with y hy
    have hL : d≤y+X := by linarith
    have hD : 0<y+X := hd.trans_le hL
    unfold C splitEvenCoefficient
    rw [Real.norm_of_nonneg (by positivity : 0≤X^2/(y+X)^3)]
    exact div_le_div_of_nonneg_left (sq_nonneg X) (pow_pos hd _) (pow_le_pow_left₀ hd.le hL _)
  have hCp : ∀ᵐ y ∂lm, 0<C y := by
    filter_upwards [hGap] with y hy
    unfold C splitEvenCoefficient
    have h : 0<y+X := by linarith
    exact div_pos (pow_pos hX _) (pow_pos h _)
  have hCs : Function.support C =ᵐ[lm] univ :=
    hCp.mono (fun _ h => by simp [Function.mem_support,h.ne'])
  have hCI : 0<∫ y, C y ∂lm :=
    (integral_pos_iff_support_of_nonneg_ae (hCp.mono (fun _ h=>h.le)) hC).2
      (by rw [measure_congr hCs]; exact Measure.measure_univ_pos.2 hm)
  have hJs : 8*Real.pi*J=∫ y,q y ∂lm := by
    simpa only [J,q,add_comm] using measured_split_guide_transform P X a b d hd hg hX.le ha.le hb.le
  have hJ's : 8*Real.pi*J'=∫ y,A y ∂lm := by
    have H₁ := measured_split_guide_transform P (X+X*z) a b d hd hg hX₁ ha.le hb.le
    have H₂ := measured_split_guide_transform P (X-X*z) a b d hd hg hX₂ ha.le hb.le
    have he (y : ℝ) : A y = (((X+X*z)+y)⁻¹+((X-X*z)+y)⁻¹)/2 := by
      unfold A splitScalar; ring_nf
    simp_rw [he]
    rw [integral_div,integral_add hp hr,← H₁,← H₂]
    unfold J' splitWork
    ring
  have hBound : ∀ᵐ y ∂lm,
      C y*z^2≤A y-q y ∧ A y-q y≤X^2*z^2/d^3 ∧ 0≤q y-(1-z^2)*A y ∧
      (z≠0 → 0<q y-(1-z^2)*A y) :=
    hGap.mono (fun y hy=>conserved_scalar_split_bounds X y z d hX hd hy hz)
  have h₁ := integral_mono_ae (hC.mul_const (z^2)) (hA.sub hq) (hBound.mono (fun _ h=>h.1))
  have h₂ := integral_mono_ae (hA.sub hq) (integrable_const (X^2*z^2/d^3)) (hBound.mono (fun _ h=>h.2.1))
  change (∫ y, C y*z^2 ∂lm) ≤ ∫ y, A y-q y ∂lm at h₁
  change (∫ y, A y-q y ∂lm) ≤ ∫ _ : ℝ, X^2*z^2/d^3 ∂lm at h₂
  rw [integral_mul_const,integral_sub hA hq,← hJ's,← hJs] at h₁
  rw [integral_sub hA hq,← hJ's,← hJs,integral_const,smul_eq_mul,mul_comm (lm.real univ)] at h₂
  have hB : 8*Real.pi*B= ∫ y,C y ∂lm := by
    unfold B quietQuadratic C lm
    field_simp [Real.pi_ne_zero]
  rw [← hB] at h₁
  have hπ : 0<8*Real.pi := by positivity
  have h₁' : B*z^2≤J'-J := by
    apply le_of_mul_le_mul_left ?_ hπ
    linarith
  have h₂' : J'-J≤(X^2*z^2/d^3)*lm.real univ/(8*Real.pi) :=
    (le_div_iff₀ hπ).2 (by linarith)
  let R := fun y => q y-(1-z^2)*A y
  have hIR : Integrable R lm := hq.sub (hA.const_mul _)
  have hRa : (∫ y,R y ∂lm)=8*Real.pi*(J-(1-z^2)*J') := by
    unfold R
    rw [integral_sub hq (hA.const_mul _),integral_const_mul,← hJs,← hJ's]
    ring
  have hR₀ : 0≤∫ y,R y ∂lm := integral_nonneg_of_ae (hBound.mono (fun _ h=>h.2.2.1))
  rw [hRa] at hR₀
  refine ⟨(div_pos hCI hπ),h₁',h₂',
     nonneg_of_mul_nonneg_right hR₀ hπ,?_⟩
  intro hn
  have hRp : ∀ᵐ y ∂lm, 0<R y := hBound.mono (fun _ h=>h.2.2.2 hn)
  have hRs : Function.support R =ᵐ[lm] univ :=
    hRp.mono (fun _ h=>by simp [Function.mem_support,h.ne'])
  have hPos : 0<∫ y,R y ∂lm :=
    (integral_pos_iff_support_of_nonneg_ae (hRp.mono (fun _ h=>h.le)) hIR).2
      (by rw [measure_congr hRs]; exact Measure.measure_univ_pos.2 hm)
  rw [hRa] at hPos
  exact pos_of_mul_pos_right hPos hπ.le

#print axioms conserved_scalar_split_identity
#print axioms actual_split_guide_and_reserve
end SAQG.Full.Dynamics.DoubleArm
