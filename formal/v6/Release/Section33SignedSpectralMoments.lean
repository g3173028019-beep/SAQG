import Release.MetricContinuum
import Mathlib.Tactic

/-! The saturated clamped law fixes the leading cubic response. Once the
actual signed coupling is represented by its absolutely integrable
spectral moments, the three cancellations are exact consequences of the
Stieltjes transform, not formal nonuniform power series. -/
namespace SAQG.Release.Section33
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def scaledResolvent (z y : ℝ) : ℝ := z/(y+z)

def signedResolvent (N : Measure ℝ) (g : ℝ→ℝ) (z : ℝ) : ℝ :=
  ∫ y : ℝ,g y/(y+z) ∂N

def cubicEuclideanU (P : Measure ℝ) (z : ℝ) : ℝ :=
  signedResolvent P (fun _=>1) z

private theorem scaledResolvent_bound {z y : ℝ} (hz : 0<z) (hy : 0≤y) :
    0≤scaledResolvent z y ∧ scaledResolvent z y≤1 :=
  ⟨div_nonneg hz.le (by positivity),(div_le_one (by positivity : 0<y+z)).mpr (by linarith)⟩

private theorem scaledResolvent_tendsto_one (y : ℝ) :
    Tendsto (fun z=>scaledResolvent z y) atTop (𝓝 1) := by
  have H : Tendsto (fun z : ℝ=>(y+z)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop y tendsto_id)
  have R := (tendsto_const_nhds (x:=(1:ℝ))).sub (H.const_mul y)
  rw [mul_zero,sub_zero] at R
  refine R.congr' ?_
  filter_upwards [eventually_gt_atTop (-y)] with z hz
  unfold scaledResolvent
  field_simp [show y+z≠0 by linarith]
  ring

private theorem scaledResolvent_measurable (z : ℝ) : Measurable (scaledResolvent z) :=
  measurable_const.div (measurable_id.add measurable_const)

private theorem resolvent_scale_integrable (N : Measure ℝ) (g : ℝ→ℝ)
    (hg : Integrable g N) (supp : ∀ᵐ y ∂N,0≤y) (z : ℝ) (hz : 0<z) :
    Integrable (fun y=>g y*scaledResolvent z y) N := by
  apply hg.norm.mono' (hg.aestronglyMeasurable.mul (scaledResolvent_measurable z).aestronglyMeasurable)
  filter_upwards [supp] with y hy
  change ‖g y*scaledResolvent z y‖≤‖g y‖
  rw [norm_mul,Real.norm_of_nonneg (scaledResolvent_bound hz hy).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (scaledResolvent_bound hz hy).2

private theorem resolvent_integrable (N : Measure ℝ) (g : ℝ→ℝ)
    (hg : Integrable g N) (supp : ∀ᵐ y ∂N,0≤y) (z : ℝ) (hz : 0<z) :
    Integrable (fun y=>g y/(y+z)) N := by
  have H := (resolvent_scale_integrable N g hg supp z hz).const_mul z⁻¹
  have E : (fun y=>z⁻¹*(g y*scaledResolvent z y))=ᵐ[N](fun y=>g y/(y+z)) := by
    filter_upwards [supp] with y hy
    unfold scaledResolvent
    field_simp [hz.ne',show y+z≠0 by positivity]
  exact H.congr E

private theorem scaled_weighted_integral_limit (N : Measure ℝ) (g : ℝ→ℝ)
    (hg : Integrable g N) (supp : ∀ᵐ y ∂N,0≤y) :
    Tendsto (fun z : ℝ=>∫ y,g y*scaledResolvent z y ∂N) atTop (𝓝 (∫ y,g y ∂N)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y=>‖g y‖)
  · refine .of_forall (fun z=>hg.aestronglyMeasurable.mul ?_)
    exact (scaledResolvent_measurable z).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    filter_upwards [supp] with y hy
    rw [norm_mul,Real.norm_of_nonneg (scaledResolvent_bound hz hy).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (scaledResolvent_bound hz hy).2
  · exact hg.norm
  · exact ae_of_all _ fun y=>by simpa only [mul_one] using (scaledResolvent_tendsto_one y).const_mul (g y)

theorem actual_cubic_drive_euclidean_leading (P : Measure ℝ) [IsProbabilityMeasure P]
    (supp : ∀ᵐ y ∂P,0≤y) :
    Tendsto (fun z : ℝ=>z^3*(-3*(cubicEuclideanU P z)^3)) atTop (𝓝 (-3)) := by
  have T := scaled_weighted_integral_limit P (fun _=>1) (integrable_const _) supp
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at T
  have E (z : ℝ) : z*cubicEuclideanU P z=∫ y,1*scaledResolvent z y ∂P := by
    unfold cubicEuclideanU signedResolvent scaledResolvent
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by change z*(1/(y+z))=1*(z/(y+z)); ring)
  have U : Tendsto (fun z : ℝ=>z*cubicEuclideanU P z) atTop (𝓝 1) :=
    T.congr (fun z=>(E z).symm)
  have V : Tendsto (fun z : ℝ=>-3*(z*cubicEuclideanU P z)^3) atTop (𝓝 (-3)) := by
    simpa using (U.pow 3).const_mul (-3:ℝ)
  exact V.congr (fun z=>by ring)

theorem original_three_signed_spectral_moments (N : Measure ℝ) (g : ℝ→ℝ)
    (supp : ∀ᵐ y ∂N,0≤y)
    (G0 : Integrable g N)
    (G1 : Integrable (fun y=>y*g y) N)
    (G2 : Integrable (fun y=>y^2*g y) N)
    (L : Tendsto (fun z=>z^3*signedResolvent N g z) atTop (𝓝 (-3))) :
    (∫ y,g y ∂N)=0 ∧ (∫ y,y*g y ∂N)=0 ∧ (∫ y,y^2*g y ∂N)= -3 := by
  let L₀ := signedResolvent N g
  let M₀ := ∫ y,g y ∂N
  let M₁ := ∫ y,y*g y ∂N
  let M₂ := ∫ y,y^2*g y ∂N
  have L₀lim : Tendsto (fun z=>z*L₀ z) atTop (𝓝 0) := by
    apply (L.div_atTop (tendsto_pow_atTop (α:=ℝ) (by decide : (2:ℕ)≠0))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    unfold L₀
    field_simp [hz.ne']
  have L₁lim : Tendsto (fun z=>z^2*L₀ z) atTop (𝓝 0) := by
    apply (L.div_atTop (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    unfold L₀
    simp only [id_eq]
    field_simp [hz.ne']
  have I₀ (z : ℝ) : z*L₀ z=∫ y,g y*scaledResolvent z y ∂N := by
    unfold L₀ signedResolvent scaledResolvent
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by change z*(g y/(y+z))=g y*(z/(y+z)); ring)
  have R₀ : M₀=0 := tendsto_nhds_unique
    ((scaled_weighted_integral_limit N g G0 supp).congr (fun z=>(I₀ z).symm)) L₀lim
  have I₁ (z : ℝ) (hz : 0<z) :
      z^2*L₀ z=z*M₀-∫ y,(y*g y)*scaledResolvent z y ∂N := by
    unfold L₀ signedResolvent M₀
    rw [←integral_const_mul,←integral_const_mul,←integral_sub (G0.const_mul _)
      (resolvent_scale_integrable N _ G1 supp z hz)]
    apply integral_congr_ae
    filter_upwards [supp] with y hy
    unfold scaledResolvent
    field_simp [show y+z≠0 by positivity]
    ring
  have R₁ : M₁=0 := by
    have E : Tendsto (fun z=>z^2*L₀ z) atTop (𝓝 (-M₁)) := by
      apply (scaled_weighted_integral_limit N _ G1 supp).neg.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
      rw [I₁ z hz,R₀,mul_zero,zero_sub]
    exact neg_eq_zero.mp (tendsto_nhds_unique E L₁lim)
  have I₂ (z : ℝ) (hz : 0<z) :
      z^3*L₀ z=z^2*M₀-z*M₁+∫ y,(y^2*g y)*scaledResolvent z y ∂N := by
    unfold L₀ signedResolvent M₀ M₁
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
    let f₀ := fun y=>z^2*g y
    let f₁ := fun y=>z*(y*g y)
    let f₂ := fun y=>(y^2*g y)*scaledResolvent z y
    have F₀ : Integrable f₀ N := G0.const_mul _
    have F₁ : Integrable f₁ N := G1.const_mul _
    have F₂ : Integrable f₂ N := resolvent_scale_integrable N _ G2 supp z hz
    change (∫ y:ℝ,z^3*(g y/(y+z)) ∂N)=(∫ y,f₀ y∂N)-(∫ y,f₁ y∂N)+(∫ y,f₂ y∂N)
    have H : (∫ y,(f₀-f₁+f₂) y∂N)=(∫ y,f₀ y∂N)-(∫ y,f₁ y∂N)+(∫ y,f₂ y∂N) :=
      (integral_add (F₀.sub F₁) F₂).trans
        (congrArg (fun z : ℝ=>z+(∫ y,f₂ y ∂N)) (integral_sub F₀ F₁))
    rw [←H]
    apply integral_congr_ae
    filter_upwards [supp] with y hy
    change z^3*(g y/(y+z))=(z^2*g y-z*(y*g y))+(y^2*g y)*scaledResolvent z y
    unfold scaledResolvent
    field_simp [show y+z≠0 by positivity]
    ring
  have E : Tendsto (fun z=>z^3*L₀ z) atTop (𝓝 M₂) := by
    apply (scaled_weighted_integral_limit N _ G2 supp).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    rw [I₂ z hz,R₀,R₁,mul_zero,mul_zero,sub_zero,zero_add]
  exact ⟨R₀,R₁,tendsto_nhds_unique E L⟩

#print axioms actual_cubic_drive_euclidean_leading
#print axioms original_three_signed_spectral_moments
end
end SAQG.Release.Section33
