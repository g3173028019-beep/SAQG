import Foundation.EndpointRadialDirichlet
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Original §4.04: true planar circular Dirichlet localization.
The test is not restricted to radial fields: apply the Bessel estimate
along every polar ray and control each radial direction by the full
sum of the two Cartesian derivative squares. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
namespace SAQG.Foundation.EndpointDiskAlignment
open Set MeasureTheory
open EndpointBesselFirstRoot EndpointRadialDirichlet
noncomputable section

def actualDisk (b : ℝ) : Set (ℝ×ℝ) := {p|p.1^2+p.2^2≤b^2}

def cartesianKinetic (f : ℝ×ℝ→ℝ) (x : ℝ×ℝ) : ℝ :=
  (fderiv ℝ f x (1,0))^2+(fderiv ℝ f x (0,1))^2

def rayTrace (f : ℝ×ℝ→ℝ) (α r : ℝ) : ℝ :=
  f (polarCoord.symm (r,α))

theorem actualDisk_closed (b : ℝ) : IsClosed (actualDisk b) :=
  isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

theorem actualDisk_compact {b : ℝ} (hb : 0≤b) : IsCompact (actualDisk b) := by
  apply ((isCompact_Icc (a := -b) (b := b)).prod isCompact_Icc).of_isClosed_subset
    (actualDisk_closed b)
  intro p hp
  have H : p.1^2+p.2^2≤b^2 := hp
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2]) hb,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.1]) hb⟩

theorem actual_polar_radius_squared (r α : ℝ) :
    (polarCoord.symm (r,α)).1^2+(polarCoord.symm (r,α)).2^2=r^2 := by
  change (r*Real.cos α)^2+(r*Real.sin α)^2=r^2
  linear_combination r^2*Real.cos_sq_add_sin_sq α

def polarAngles : Set ℝ := Ioo (-Real.pi) Real.pi

theorem weighted_rays_integrable (b : ℝ) (F : ℝ×ℝ→ℝ) (HF : Continuous F) :
    IntegrableOn (fun p : ℝ×ℝ=>p.1*F (polarCoord.symm p)) (Ioc 0 b×ˢ polarAngles) := by
  have cg := continuous_fst.mul (HF.comp continuous_polarCoord_symm)
  have I : IntegrableOn (fun p : ℝ×ℝ=>p.1*F (polarCoord.symm p))
      (Icc 0 b×ˢ Icc (-Real.pi) Real.pi) :=
    cg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact I.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)

theorem actual_disk_polar_integral {b : ℝ} (hb : 0≤b) (F : ℝ×ℝ→ℝ) (HF : Continuous F) :
    (∫ z in actualDisk b,F z) =
      ∫ α in Ioo (-Real.pi) Real.pi,∫ r in 0..b,r*F (polarCoord.symm (r,α)) := by
  let T := polarCoord.target
  let A := polarAngles
  let S := polarCoord.symm ⁻¹' actualDisk b
  let G : ℝ×ℝ→ℝ := fun p=>p.1*F (polarCoord.symm p)
  have mD := (actualDisk_closed b).measurableSet
  have mS : MeasurableSet S := continuous_polarCoord_symm.measurable mD
  have E : T∩S=Ioc 0 b×ˢ A := by
    ext p
    change (p.1∈Ioi (0:ℝ) ∧ p.2∈A) ∧
      (polarCoord.symm p).1^2+(polarCoord.symm p).2^2≤b^2 ↔ p.1∈Ioc 0 b ∧ p.2∈A
    rw [actual_polar_radius_squared p.1 p.2]
    constructor
    · rintro ⟨⟨hr,hα⟩,hs⟩
      exact ⟨⟨hr,le_of_sq_le_sq hs hb⟩,hα⟩
    · rintro ⟨⟨hr,hs⟩,hα⟩
      exact ⟨⟨hr,hα⟩,(sq_le_sq₀ hr.le hb).2 hs⟩
  have pForm : (fun p : ℝ×ℝ=>p.1 • ((actualDisk b).indicator F) (polarCoord.symm p))=S.indicator G := by
    funext p
    change p.1*((actualDisk b).indicator F (polarCoord.symm p))=S.indicator G p
    by_cases H : p∈S
    · have h : polarCoord.symm p∈actualDisk b := H
      rw [Set.indicator_of_mem h,Set.indicator_of_mem H]
    · have h : polarCoord.symm p∉actualDisk b := H
      rw [Set.indicator_of_notMem h,Set.indicator_of_notMem H,mul_zero]
  rw [←integral_indicator mD,←integral_comp_polarCoord_symm,pForm,setIntegral_indicator mS,E]
  have Fs : (∫ z in Ioc 0 b×ˢ A,G z) =
      ∫ α in A,∫ r in Ioc 0 b,G (r,α) := by
    change (∫ z in Ioc 0 b×ˢ A,G z ∂((volume : Measure ℝ).prod volume)) = _
    rw [←Measure.prod_restrict]
    have hI : Integrable G ((volume.restrict (Ioc 0 b)).prod (volume.restrict A)) := by
      rw [Measure.prod_restrict]
      exact weighted_rays_integrable b F HF
    exact integral_prod_symm G hI
  simp_rw [intervalIntegral.integral_of_le hb]
  exact Fs

theorem rayTrace_contDiff (f : ℝ×ℝ→ℝ) (F : ContDiff ℝ 1 f) (α : ℝ) :
    ContDiff ℝ 1 (rayTrace f α) := by
  change ContDiff ℝ 1 (fun r : ℝ=>f (r*Real.cos α,r*Real.sin α))
  exact F.comp ((contDiff_id.mul contDiff_const).prodMk (contDiff_id.mul contDiff_const))

theorem rayTrace_radial_kinetic_le (f : ℝ×ℝ→ℝ) (F : Differentiable ℝ f) (r α : ℝ) :
    (deriv (rayTrace f α) r)^2≤cartesianKinetic f (polarCoord.symm (r,α)) := by
  let p := polarCoord.symm (r,α)
  let D := fderiv ℝ f p
  let a := D (1,0)
  let b := D (0,1)
  have M : HasDerivAt (fun r : ℝ=>(r*Real.cos α,r*Real.sin α)) (Real.cos α,Real.sin α) r :=
    ((hasDerivAt_id r).mul_const (Real.cos α)).prodMk ((hasDerivAt_id r).mul_const (Real.sin α)) |>.congr_deriv (by simp)
  have d : HasDerivAt (rayTrace f α) (D (Real.cos α,Real.sin α)) r :=
    (F p).hasFDerivAt.comp_hasDerivAt r M
  have h : (Real.cos α,Real.sin α)= Real.cos α • ((1,0):ℝ×ℝ)+Real.sin α • ((0,1):ℝ×ℝ) := by
    ext <;> simp
  have hx : D (Real.cos α,Real.sin α)=Real.cos α*a+Real.sin α*b := by
    rw [h,map_add,map_smul,map_smul]
    rfl
  rw [d.deriv,hx]
  change (Real.cos α*a+Real.sin α*b)^2≤a^2+b^2
  have e : a^2+b^2-(Real.cos α*a+Real.sin α*b)^2=(Real.sin α*a-Real.cos α*b)^2 := by
    linear_combination -(a^2+b^2)*Real.cos_sq_add_sin_sq α
  nlinarith [sq_nonneg (Real.sin α*a-Real.cos α*b)]

theorem weighted_integrated_rays_integrable {b : ℝ} (hb : 0≤b)
    (F : ℝ×ℝ→ℝ) (HF : Continuous F) :
    Integrable (fun α=>∫ r in 0..b,r*F (polarCoord.symm (r,α))) (volume.restrict polarAngles) := by
  let G : ℝ×ℝ→ℝ := fun p=>p.1*F (polarCoord.symm p)
  have hi : Integrable G ((volume.restrict (Ioc 0 b)).prod (volume.restrict polarAngles)) := by
    rw [Measure.prod_restrict]
    exact weighted_rays_integrable b F HF
  simp_rw [intervalIntegral.integral_of_le hb]
  exact hi.integral_prod_right

theorem cartesianKinetic_continuous (f : ℝ×ℝ→ℝ) (F : ContDiff ℝ 1 f) :
    Continuous (cartesianKinetic f) :=
  (((F.continuous_fderiv_apply (by norm_num)).comp
    (continuous_id.prodMk (continuous_const (y:=((1,0):ℝ×ℝ))))).pow 2).add
    (((F.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk (continuous_const (y:=((0,1):ℝ×ℝ))))).pow 2)

theorem actual_real_disk_rayleigh (R b j : ℝ) (hR : 0<R) (hb : 0≤b) (hbR : b<R)
    (hj : 0<j) (Hj : ∀ x : ℝ, 0<x → x<j → 0<Jzero x)
    (f : ℝ×ℝ→ℝ) (F : ContDiff ℝ 1 f)
    (zeroBeyond : ∀ p : ℝ×ℝ,b^2≤p.1^2+p.2^2 → f p=0) :
    (j/R)^2*(∫ p in actualDisk R,(f p)^2) ≤ ∫ p in actualDisk R,cartesianKinetic f p := by
  let k := j/R
  let Q := fun p=> (f p)^2
  let E := cartesianKinetic f
  let M := fun α=>∫ r in 0..b,r*Q (polarCoord.symm (r,α))
  let H := fun α=>∫ r in 0..b,r*E (polarCoord.symm (r,α))
  have hkb : k*b<j := by
    rw [show k*b=j*(b/R) by dsimp [k]; ring]
    exact (mul_lt_mul_of_pos_left ((div_lt_one hR).2 hbR) hj).trans_eq (mul_one _)
  have I (α : ℝ) : k^2*M α≤H α := by
    have G := rayTrace_contDiff f F α
    have endZero : rayTrace f α b=0 := by
      apply zeroBeyond
      rw [actual_polar_radius_squared]
    have first := actual_bessel_weighted_ground_state k b hb
      (besselPhi_pos_before_zero (div_pos hj hR) hb hkb Hj) (rayTrace f α) G endZero
    apply first.trans
    apply intervalIntegral.integral_mono_on hb
    · exact (continuous_id.mul (G.continuous_deriv_one.pow 2)).intervalIntegrable 0 b
    · have C : Continuous (fun r : ℝ=>r*E (polarCoord.symm (r,α))) :=
        continuous_id.mul ((cartesianKinetic_continuous f F).comp
          (continuous_polarCoord_symm.comp (continuous_id.prodMk continuous_const)))
      exact C.intervalIntegrable 0 b
    · exact fun r hr=>mul_le_mul_of_nonneg_left
        (rayTrace_radial_kinetic_le f (F.differentiable (by norm_num)) r α) hr.1
  have iM : Integrable M (volume.restrict polarAngles) := weighted_integrated_rays_integrable hb Q (F.continuous.pow 2)
  have iH : Integrable H (volume.restrict polarAngles) := weighted_integrated_rays_integrable hb E (cartesianKinetic_continuous f F)
  have D₀ : (actualDisk b : Set (ℝ×ℝ)) ⊆ actualDisk R :=
    fun p hp=>(show p.1^2+p.2^2≤b^2 from hp).trans ((sq_le_sq₀ hb hR.le).2 hbR.le)
  have QB : (∫ p in actualDisk R,Q p) = ∫ p in actualDisk b,Q p := by
    rw [←integral_indicator (actualDisk_closed R).measurableSet,←integral_indicator (actualDisk_closed b).measurableSet]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    by_cases hp : p∈actualDisk b
    · rw [Set.indicator_of_mem hp,Set.indicator_of_mem (D₀ hp)]
    · have Z : Q p=0 := by
        have hq : b^2<p.1^2+p.2^2 := lt_of_not_ge hp
        simp [Q,zeroBeyond p hq.le]
      rw [Set.indicator_of_notMem hp]
      by_cases h : p∈actualDisk R
      · rw [Set.indicator_of_mem h,Z]
      · exact Set.indicator_of_notMem h _
  have EB : (∫ p in actualDisk b,E p) ≤ ∫ p in actualDisk R,E p :=
    setIntegral_mono_set
      ((cartesianKinetic_continuous f F).continuousOn.integrableOn_compact (actualDisk_compact hR.le))
      (Filter.Eventually.of_forall (fun p=>add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (Filter.Eventually.of_forall D₀)
  calc
    _ = k^2*(∫ p in actualDisk b,Q p) := by rw [←QB]
    _ = ∫ α in polarAngles,k^2*M α := by
      rw [integral_const_mul,actual_disk_polar_integral hb Q (F.continuous.pow 2)]
      rfl
    _ ≤ ∫ α in polarAngles,H α := integral_mono (iM.const_mul _) iH I
    _ = ∫ p in actualDisk b,E p := by
      rw [actual_disk_polar_integral hb E (cartesianKinetic_continuous f F)]
      rfl
    _ ≤ _ := EB

#print axioms actual_polar_radius_squared
#print axioms actual_disk_polar_integral
#print axioms rayTrace_radial_kinetic_le
#print axioms actual_real_disk_rayleigh
end
end SAQG.Foundation.EndpointDiskAlignment
