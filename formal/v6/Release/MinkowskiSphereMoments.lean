import Release.MinkowskiBallMoments
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! From the actual spatial ball moments to true Haar surface moments:
the scalar radius is restricted to the actual punctured unit ball.
This uses Mathlib's spherical polar measure, not an asserted angle law. -/
namespace SAQG.Release.MinkowskiSphere
open MeasureTheory Metric Set WithLp
open scoped ENNReal Interval NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

abbrev Surface3 := sphere (0:Space3) 1
def surface3 : Measure Surface3 := (volume : Measure Space3).toSphere

instance surface3_finite : IsFiniteMeasure surface3 := by
  unfold surface3
  infer_instance

theorem dim_space3 : Module.finrank ℝ Space3 = 3 := by
  calc
    _ = Module.finrank ℝ (ℝ × ℂ) := (WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq
    _ = _ := by simp [Module.finrank_prod,Complex.finrank_real_complex]

theorem radialMoment (n : ℕ) :
    (∫ r : Ioi (0:ℝ), if (r:ℝ)≤1 then (r:ℝ)^n else 0
      ∂Measure.volumeIoiPow 2) = (1:ℝ)/(n+3) := by
  let g : ℝ→ℝ := fun r => if r≤1 then (r^2)*(r^n) else 0
  have he : (∫ r : Ioi (0:ℝ), if (r:ℝ)≤1 then (r:ℝ)^n else 0
      ∂Measure.volumeIoiPow 2) = ∫ r in Ioi (0:ℝ), g r := by
    simp only [Measure.volumeIoiPow,ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul,← integral_subtype_comap measurableSet_Ioi g]
    · apply integral_congr_ae
      apply ae_of_all
      intro r
      dsimp only
      rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),smul_eq_mul]
      by_cases hr : (r:ℝ)≤1 <;> simp [g,hr]
    · exact (measurable_subtypeVal.pow_const 2).real_toNNReal
  rw [he]
  have hg : g = (Iic (1:ℝ)).indicator (fun r : ℝ => r^(n+2)) := by
    funext r
    by_cases hr : r≤1 <;> simp [g,hr,pow_add,mul_comm]
  rw [hg,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  rw [show Iic (1:ℝ) ∩ Ioi 0 = Ioc 0 1 from by ext x; simp [and_comm] ]
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num [Nat.cast_add,add_assoc]

theorem homogeneous_polar_moment (n : ℕ) (f : Space3→ℝ)
    (hhom : ∀ (r : ℝ) x, f (r • x)=r^n*f x) :
    (∫ x in ball3, f x) = (∫ ω : Surface3, f ω ∂surface3)/(n+3) := by
  let F : Space3→ℝ := ball3.indicator f
  let g : Ioi (0:ℝ)→ℝ := fun r => if (r:ℝ)≤1 then (r:ℝ)^n else 0
  let pol := (homeomorphUnitSphereProd Space3).toMeasurableEquiv
  have hp : MeasurePreserving pol ((volume : Measure Space3).comap (↑))
      (surface3.prod (Measure.volumeIoiPow 2)) := by
    simpa [pol,surface3,dim_space3] using (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hF (z : Surface3 × Ioi (0:ℝ)) : F (pol.symm z).val=f z.1*g z.2 := by
    have hnorm : ‖(z.1:Space3)‖=1 := by
      have H := z.1.2
      rwa [mem_sphere,dist_zero_right] at H
    have hpol : (pol.symm z).val=(z.2:ℝ) • (z.1:Space3) :=
      homeomorphUnitSphereProd_symm_apply_coe Space3 z
    have hr : 0≤(z.2:ℝ) := z.2.2.le
    rw [hpol]
    have hb : (z.2:ℝ) • (z.1:Space3)∈ball3 ↔ (z.2:ℝ)≤1 := by
      simp [ball3,mem_closedBall,dist_zero_right,norm_smul,hnorm,Real.norm_of_nonneg hr]
    by_cases H : (z.2:ℝ)≤1 <;> simp [F,g,hb,H,hhom,mul_comm]
  calc
    _ = ∫ x : Space3, F x := (integral_indicator measurableSet_closedBall).symm
    _ = ∫ x : ({(0:Space3)}ᶜ : Set Space3), F x.val ∂((volume : Measure Space3).comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ z : Surface3×Ioi (0:ℝ), F (pol.symm z).val
          ∂surface3.prod (Measure.volumeIoiPow 2) :=
      (hp.symm.integral_comp' (fun x => F x.val)).symm
    _ = ∫ z : Surface3×Ioi (0:ℝ), f z.1*g z.2
          ∂surface3.prod (Measure.volumeIoiPow 2) :=
      integral_congr_ae (ae_of_all _ hF)
    _ = _ := by rw [integral_prod_mul (fun ω : Surface3 => f ω) g]
                dsimp [g]
                rw [radialMoment]
                ring

theorem axial_surface_moment (n : ℕ) :
    (∫ ω : Surface3, (axial ω)^n ∂surface3) =
      (n+3)*Real.pi * ∫ z in axialInterval, (1-z^2)*z^n := by
  have hhom (r : ℝ) (x : Space3) : axial (r • x)^n=r^n*axial x^n := by
    change (r*axial x)^n=_
    rw [mul_pow]
  have h := homogeneous_polar_moment n (fun x => axial x^n) hhom
  rw [ball_axial_moment] at h
  have hn : (n:ℝ)+3≠0 := by positivity
  exact ((eq_div_iff hn).1 h).symm.trans (by ring)

#print axioms homogeneous_polar_moment
#print axioms axial_surface_moment
end
end SAQG.Release.MinkowskiSphere
