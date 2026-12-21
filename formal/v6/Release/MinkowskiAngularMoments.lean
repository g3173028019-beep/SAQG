import Release.MinkowskiSphereMoments
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Exact law for projections of the genuine spatial sphere. Haar
polar moments derived from ball slices are rotated by a
measure-preserving real linear isometry. The comparison interval has
literal normalized Lebesgue measure, not a prescribed sphere density. -/
namespace SAQG.Release.MinkowskiSphere
open MeasureTheory Metric Set WithLp
open scoped ENNReal Interval InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

theorem interval_moment_relation (n : ℕ) :
    (n+3:ℝ)*(∫ z in axialInterval, (1-z^2)*z^n) =
      2*∫ z in axialInterval, z^n := by
  have hle : (-1:ℝ)≤1 := by norm_num
  simp only [axialInterval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle]
  have he : (∫ z in (-1:ℝ)..1, (1-z^2)*z^n) =
      ∫ z in (-1:ℝ)..1, z^n-z^(n+2) := by
    apply intervalIntegral.integral_congr
    intro z _
    change (1-z^2)*z^n=z^n-z^(n+2)
    rw [pow_add]
    ring
  have h1i : IntervalIntegrable (fun z : ℝ => z^n) volume (-1) 1 :=
    (continuous_id.pow n).intervalIntegrable _ _
  have h2i : IntervalIntegrable (fun z : ℝ => z^(n+2)) volume (-1) 1 :=
    (continuous_id.pow (n+2)).intervalIntegrable _ _
  rw [he,intervalIntegral.integral_sub h1i h2i,integral_pow,integral_pow]
  have hp : (-1:ℝ)^(n+2+1)=(-1:ℝ)^(n+1) := by
    rw [show n+2+1=n+1+2 by omega,pow_add]
    norm_num
  rw [hp]
  simp only [one_pow,Nat.cast_add,Nat.cast_ofNat]
  have h1 : (n:ℝ)+1≠0 := by positivity
  have h3 : (n:ℝ)+2+1≠0 := by positivity
  field_simp
  ring

theorem axial_surface_uniform (n : ℕ) :
    (∫ ω : Surface3, (axial ω)^n ∂surface3) =
      2*Real.pi * ∫ z in axialInterval, z^n := by
  rw [axial_surface_moment]
  calc
    _ = Real.pi*((n+3:ℝ)*(∫ z in axialInterval, (1-z^2)*z^n)) := by ring
    _ = _ := by rw [interval_moment_relation]; ring

theorem surface_mass_real : surface3.real univ = 4*Real.pi := by
  have h := axial_surface_uniform 0
  norm_num only [pow_zero,integral_const,setIntegral_const,smul_eq_mul,mul_one] at h
  simp only [Measure.real_def,Measure.restrict_apply_univ] at h
  rw [axialInterval,Real.volume_Icc,ENNReal.toReal_ofReal (show 0≤(1:ℝ)-(-1) by norm_num)] at h
  change (surface3 univ).toReal = 4*Real.pi
  rw [h]
  ring

def unitSphereLaw : Measure Surface3 := (surface3 univ)⁻¹ • surface3

instance unitSphereLaw_probability : IsProbabilityMeasure unitSphereLaw := by
  have hpos : 0<surface3.real univ := by rw [surface_mass_real]; positivity
  have h0 : surface3 univ ≠ 0 := fun h => by simp [Measure.real_def,h] at hpos
  exact ⟨by rw [unitSphereLaw,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 (measure_lt_top _ _).ne]⟩

def axisVector (r : ℝ) : Space3 := toLp (2:ℝ≥0∞) (r,(0:ℂ))

theorem axisVector_norm (r : ℝ) : ‖axisVector r‖=|r| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖r‖^2+‖(0:ℂ)‖^2=|r|^2
  simp [Real.norm_eq_abs]

theorem axisVector_inner (r : ℝ) (x : Space3) : inner ℝ (axisVector r) x = r*axial x := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ r x.fst + inner ℝ (0:ℂ) x.snd = _
  simp [axial,mul_comm]

theorem ball_rotation (L : Space3 ≃ₗᵢ[ℝ] Space3) (f : Space3→ℝ) :
    (∫ x in ball3, f (L x))=(∫ x in ball3, f x) := by
  rw [← integral_indicator (show MeasurableSet ball3 from measurableSet_closedBall),
    ← integral_indicator (show MeasurableSet ball3 from measurableSet_closedBall)]
  have hL (x : Space3) : L x∈ball3 ↔ x∈ball3 := by
    simp [ball3,mem_closedBall,dist_zero_right]
  have he : (fun x=>ball3.indicator (fun y=>f (L y)) x) =
      (fun x=>ball3.indicator f (L x)) := by
    funext x
    by_cases h : x∈ball3 <;> simp [h,(hL x)]
  rw [he]
  exact L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (ball3.indicator f)

theorem angular_surface_moment (p : Space3) (n : ℕ) :
    (∫ ω : Surface3, (inner ℝ p (ω:Space3))^n ∂surface3) =
      ‖p‖^n*(∫ ω : Surface3, (axial ω)^n ∂surface3) := by
  let w := axisVector ‖p‖
  let L := (ℝ ∙ (p-w))ᗮ.reflection
  have hnorm : ‖p‖=‖w‖ := by simp [w,axisVector_norm]
  have hLp : L p = w := Submodule.reflection_sub hnorm
  have hI : (∫ x in ball3, (inner ℝ p x)^n) =
      (∫ x in ball3, (inner ℝ w x)^n) := by
    calc
      _ = ∫ x in ball3, (inner ℝ w (L x))^n := by
        apply setIntegral_congr_fun (show MeasurableSet ball3 from measurableSet_closedBall)
        intro x _
        change (inner ℝ p x)^n=(inner ℝ w (L x))^n
        rw [← hLp,L.inner_map_map]
      _ = _ := ball_rotation L (fun x=> (inner ℝ w x)^n)
  have hom (v : Space3) (r : ℝ) (x : Space3) :
      (inner ℝ v (r • x))^n=r^n*(inner ℝ v x)^n := by rw [real_inner_smul_right,mul_pow]
  rw [homogeneous_polar_moment n _ (hom p),homogeneous_polar_moment n _ (hom w)] at hI
  have hne : (n:ℝ)+3≠0 := by positivity
  have hh := (div_left_inj₀ hne).mp hI
  rw [hh]
  simp only [w,axisVector_inner,mul_pow,integral_const_mul]

theorem angular_probability_moment (p : Space3) (n : ℕ) :
    (∫ ω : Surface3, (inner ℝ p (ω:Space3))^n ∂unitSphereLaw) =
      (1/2:ℝ) * ∫ z in axialInterval, (‖p‖*z)^n := by
  rw [unitSphereLaw,integral_smul_measure,ENNReal.toReal_inv,← Measure.real_def,
    surface_mass_real,smul_eq_mul,angular_surface_moment,axial_surface_uniform]
  simp only [mul_pow,integral_const_mul]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms axial_surface_uniform
#print axioms angular_probability_moment
end
end SAQG.Release.MinkowskiSphere
