import Gravity.Section27PillowPeriodicRHS
import Gravity.Section27PillowPolarMean
import Gravity.Section27TorusPeriodicDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The ordinary normalized Haar mean of a genuine compact profile placed
at any actual pillow corner; period 32 contributes exactly 1/1024.
Reconstructed after workspace loss. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set MeasureTheory
open SAQG.Gravity.Section27Fourier
noncomputable section
set_option maxHeartbeats 1600000

local instance pillowMeanCircleVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

def pillowProfilePlane (f : ℝ→ℝ) (v : Bool×Bool) (x : Plane) : ℝ :=
  f (pillowCornerDistSq v (x 0,x 1))

theorem pillow_profile_plane_periodic (f : ℝ→ℝ) (v : Bool×Bool) :
    LatticePeriodic (pillowProfilePlane f v) := by
  apply latticePeriodic_of_axes
  intro i x
  fin_cases i
  · simpa [pillowProfilePlane,Pi.add_apply,Pi.single_apply] using
      congrArg f (pillow_corner_dist_periodic_x v (x 0) (x 1))
  · simpa [pillowProfilePlane,Pi.add_apply,Pi.single_apply] using
      congrArg f (pillow_corner_dist_periodic_y v (x 0) (x 1))

def pillowProfileTorus (f : ℝ→ℝ) (v : Bool×Bool) : UnitAddTorus (Fin 2)→ℝ :=
  descend (pillowProfilePlane f v)

theorem pillow_profile_torus_wrap (f : ℝ→ℝ) (v : Bool×Bool) (x : Plane) :
    pillowProfileTorus f v (wrap x)=pillowProfilePlane f v x :=
  descend_wrap _ (pillow_profile_plane_periodic f v) x

theorem pillow_profile_torus_continuous (f : ℝ→ℝ) (F : Continuous f) (v : Bool×Bool) :
    Continuous (pillowProfileTorus f v) := by
  apply continuous_descend _ (pillow_profile_plane_periodic f v)
  apply F.comp
  have H : Continuous (fun x : Plane=>pillowTranslate v (x 0,x 1)) := by
    unfold pillowTranslate
    fun_prop
  exact pillow_spatial_dist_sq_continuous.comp H

/-- The radius may be any nonnegative real below the half width; the
profile cutoff is only used to extend the lifted integral by zero. -/
theorem actual_pillow_torus_radial_profile_mean (f : ℝ→ℝ) (F : Continuous f)
    (v : Bool×Bool) (R : ℝ) (R0 : 0≤R) (R16 : R≤16) (Z : ∀ s≥R^2, f s=0) :
    (∫ z, pillowProfileTorus f v z) =
      Real.pi/1024*(∫ s in (0:ℝ)..R^2,f s) := by
  let c : ℝ×ℝ := (pillowCornerCentreCoord v.1,pillowCornerCentreCoord v.2)
  let a : Plane := fun i=>if i=0 then c.1-1/2 else c.2-1/2
  let B : Set (ℝ×ℝ) := Ioc (c.1-1/2) (c.1+1/2) ×ˢ Ioc (c.2-1/2) (c.2+1/2)
  let e : Plane ≃ᵐ (ℝ×ℝ) := MeasurableEquiv.finTwoArrow
  have hB : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioc
  have Be : {x : Plane | ∀ i, x i∈Ioc (a i) (a i+1)} = e ⁻¹' B := by
    ext x
    simp [a,B,e,Fin.forall_fin_two]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
      exact ⟨⟨h₁,by linarith⟩,⟨h₃,by linarith⟩⟩
  have H := UnitAddTorus.integral_preimage (pillowProfileTorus f v) a
  change (∫ z, pillowProfileTorus f v z) =
    ∫ x in {x : Plane | ∀ i, x i∈Ioc (a i) (a i+1)},pillowProfileTorus f v (wrap x) at H
  rw [H,Be]
  simp_rw [pillow_profile_torus_wrap]
  change (∫ x in e ⁻¹' B,f (pillowCornerDistSq v (e x)))=_
  have EP : MeasurePreserving e (volume : Measure Plane) (volume : Measure (ℝ×ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  have E' := EP.setIntegral_preimage_emb e.measurableEmbedding (fun q=>f (pillowCornerDistSq v q)) B
  change (∫ x in e ⁻¹' B,f (pillowCornerDistSq v (e x))) =
    (∫ q in B,f (pillowCornerDistSq v q)) at E'
  rw [E']
  let g := fun q : ℝ×ℝ=>f (cornerNormSq q)
  have I : (∫ q in B,f (pillowCornerDistSq v q))=∫ q,g ((32:ℝ) • (q-c)) := by
    rw [← integral_indicator hB]
    apply integral_congr_ae
    exact ae_of_all _ (fun q=>by
      by_cases h : q∈B
      · have h₁ : |q.1-c.1|≤1/2 := abs_le.mpr ⟨by linarith [h.1.1],by linarith [h.1.2]⟩
        have h₂ : |q.2-c.2|≤1/2 := abs_le.mpr ⟨by linarith [h.2.1],by linarith [h.2.2]⟩
        rw [indicator_of_mem h]
        unfold pillowCornerDistSq pillowSpatialDistSq pillowTranslate g cornerNormSq
        change f ((pillowAxialDistance (q.1-c.1))^2+(pillowAxialDistance (q.2-c.2))^2) =
          f ((32*(q.1-c.1))^2+(32*(q.2-c.2))^2)
        rw [pillow_axial_distance_near_origin _ h₁,pillow_axial_distance_near_origin _ h₂]
        simp only [mul_pow,sq_abs]
      · rw [indicator_of_notMem h]
        symm
        apply Z
        have a₁ : (1/2:ℝ) ≤ |q.1-c.1| ∨ (1/2:ℝ) ≤ |q.2-c.2| := by
          by_contra! H
          exact h ⟨⟨by linarith [(abs_lt.mp H.1).1],by linarith [(abs_lt.mp H.1).2]⟩,
            ⟨by linarith [(abs_lt.mp H.2).1],by linarith [(abs_lt.mp H.2).2]⟩⟩
        change R^2≤(32*(q.1-c.1))^2+(32*(q.2-c.2))^2
        have r := (sq_le_sq₀ R0 (by norm_num : (0:ℝ)≤16)).2 R16
        rcases a₁ with X|Y
        · have s := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (abs_nonneg _)).2 X
          rw [sq_abs] at s
          nlinarith only [r,s,sq_nonneg (32*(q.2-c.2))]
        · have s := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (abs_nonneg _)).2 Y
          rw [sq_abs] at s
          nlinarith only [r,s,sq_nonneg (32*(q.1-c.1))])
  rw [I]
  have A : (∫ q : ℝ×ℝ,g ((32:ℝ) • (q-c))) = ∫ q : ℝ×ℝ,g ((32:ℝ) • q) := by
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (fun q : ℝ×ℝ=>g ((32:ℝ) • q)) (-c)
  rw [A,Measure.integral_comp_smul_of_nonneg volume g 32 (hR:=by norm_num)]
  have N : Module.finrank ℝ (ℝ×ℝ)=2 := by norm_num [Module.finrank_prod]
  rw [N,smul_eq_mul]
  have J : (∫ q,g q)=(∫ q in {q : ℝ×ℝ | cornerNormSq q≤R^2},g q) := by
    let D : Set (ℝ×ℝ) := {q | cornerNormSq q≤R^2}
    have Dm : MeasurableSet D :=
      (isClosed_le (by unfold cornerNormSq; fun_prop) continuous_const).measurableSet
    change (∫ q,g q)=(∫ q in D,g q)
    rw [← integral_indicator Dm]
    apply integral_congr_ae
    exact ae_of_all _ (fun q=>by
      by_cases h : q∈D
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact Z _ (le_of_lt (lt_of_not_ge h)))
  rw [J]
  change ((32:ℝ)^2)⁻¹ * (∫ q in {q : ℝ×ℝ | cornerNormSq q≤R^2}, f (cornerNormSq q)) = _
  rw [actual_pillow_ordinary_disk_integral_squared f F R R0]
  ring

#print axioms pillow_profile_plane_periodic
#print axioms pillow_profile_torus_wrap
#print axioms pillow_profile_torus_continuous
#print axioms actual_pillow_torus_radial_profile_mean
end
end SAQG.Full.Gravity.ProductScreen
