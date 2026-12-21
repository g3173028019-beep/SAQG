import Release.LogDispersion
import Release.ActualInverseMoments
import Release.RecordBandOptics

/-! Original §33: the signed cubic transform is a boundary
reconstruction, not a positive spectral representation or an
assumed signed-resolvent identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Filter MeasureTheory Set Complex
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.LogDispersion

def signedComplexResolvent (μ : Measure ℝ) (q : ℝ→ℝ) (z : ℂ) : ℂ :=
  ∫ y : ℝ,(q y:ℂ)/((y:ℂ)+z) ∂μ

def normalizedCubicDrive (P : Measure ℝ) (z : ℂ) : ℂ :=
  -3*(signedComplexResolvent P (fun _=>1) z)^3

theorem original_signed_resolvent_positive_axis_bound (μ : Measure ℝ) (q : ℝ→ℝ)
    (I : Integrable q μ) (support : ∀ᵐ y ∂μ,0≤y) (x : ℝ) (hx : 0<x) :
    ‖signedComplexResolvent μ q (x:ℂ)‖≤(∫ y,‖q y‖ ∂μ)/x := by
  unfold signedComplexResolvent
  rw [←integral_div]
  apply norm_integral_le_of_norm_le (I.norm.div_const x)
  filter_upwards [support] with y hy
  rw [norm_div,←Complex.ofReal_add,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0≤y+x)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hx (by linarith)

theorem original_signed_resolvent_positive_axis_decay (μ : Measure ℝ) (q : ℝ→ℝ)
    (I : Integrable q μ) (support : ∀ᵐ y ∂μ,0≤y) :
    Tendsto (fun x : ℝ=>signedComplexResolvent μ q (x:ℂ)) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  have B : Tendsto (fun x : ℝ=>(∫ y,‖q y‖ ∂μ)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop)
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) ?_ B
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact original_signed_resolvent_positive_axis_bound μ q I support x hx

/-- The unsubtracted transform follows from continuation of the two
literal resolvents, a bounded imaginary part and their physical
trace agreement. No equality of real boundary parts is assumed; the
remaining real constant is removed by the actual Euclidean decay. -/
theorem original_unsubtracted_cubic_from_signed_lip
    (P : Measure ℝ) [IsProbabilityMeasure P] (N : Measure ℝ) (g : ℝ→ℝ)
    (hP : ∀ᵐ y ∂P,0≤y) (hN : ∀ᵐ y ∂N,0≤y) (hg : Integrable g N)
    (U T : ℂ→ℂ)
    (U_holo : DiffContOnCl ℂ U Lower) (T_holo : DiffContOnCl ℂ T Lower)
    (U_actual : ∀ z∈Lower,U z=normalizedCubicDrive P z)
    (T_actual : ∀ z∈Lower,T z=signedComplexResolvent N g z)
    (U_euclid : ∀ x : ℝ,0<x → U (x:ℂ)=normalizedCubicDrive P (x:ℂ))
    (T_euclid : ∀ x : ℝ,0<x → T (x:ℂ)=signedComplexResolvent N g (x:ℂ))
    (trace : ∀ x : ℝ,(U (x:ℂ)).im=(T (x:ℂ)).im)
    (M : ℝ) (imagBound : ∀ z∈Lower,|(U z-T z).im|≤M) :
    ∀ z∈Lower,normalizedCubicDrive P z=signedComplexResolvent N g z := by
  let A := U-T
  let B := A-fun _=>A 0
  have HB : DiffContOnCl ℂ B Lower :=
    (U_holo.sub T_holo).sub_const _
  have im0 : (A 0).im=0 := by
    have H := trace 0
    simp only [Complex.ofReal_zero] at H
    exact sub_eq_zero.mpr H
  have Br (x : ℝ) : (B (x:ℂ)).im=0 := by
    change (U (x:ℂ)-T (x:ℂ)-A 0).im=0
    simp only [Complex.sub_im,trace,sub_self,im0]
  have Bd : ∀ z∈Lower,|(B z).im|≤M := by
    intro z hz
    change |(U z-T z-A 0).im|≤M
    simpa only [Complex.sub_im,im0,sub_zero] using imagBound z hz
  have zero : B 0=0 := sub_self _
  have Z : ∀ z : ℂ,z.im≤0→B z=0 :=
    lower_boundary_unique B M HB Bd Br zero
  have eu : Tendsto (fun x : ℝ=>U (x:ℂ)) atTop (𝓝 0) := by
    have d := original_signed_resolvent_positive_axis_decay P (fun _=>1) (integrable_const _) hP
    have c := (d.pow 3).const_mul (-3:ℂ)
    simp only [zero_pow (by decide : (3:ℕ)≠0),mul_zero] at c
    exact c.congr' ((eventually_gt_atTop (0:ℝ)).mono (fun x hx=>(U_euclid x hx).symm))
  have et : Tendsto (fun x : ℝ=>T (x:ℂ)) atTop (𝓝 0) :=
    (original_signed_resolvent_positive_axis_decay N g hg hN).congr'
      ((eventually_gt_atTop (0:ℝ)).mono (fun x hx=>(T_euclid x hx).symm))
  have dc : Tendsto (fun x : ℝ=>A (x:ℂ)) atTop (𝓝 0) := by simpa only [A,Pi.sub_apply,sub_zero] using eu.sub et
  have cst : ∀ x : ℝ,A (x:ℂ)=A 0 :=
    fun x=>sub_eq_zero.mp (Z (x:ℂ) (by simp))
  have norm0 : A 0=0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun x=>(cst x).symm)) dc
  intro z hz
  rw [←U_actual z hz,←T_actual z hz,←sub_eq_zero]
  have h : A z=A 0 := sub_eq_zero.mp (Z z hz.le)
  exact h.trans norm0

#print axioms original_signed_resolvent_positive_axis_bound
#print axioms original_signed_resolvent_positive_axis_decay
#print axioms original_unsubtracted_cubic_from_signed_lip
end SAQG.Release.Section33
