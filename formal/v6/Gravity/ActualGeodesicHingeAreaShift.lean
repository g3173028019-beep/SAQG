import Gravity.ActualStrictHingeRemainder
import Gravity.ReggeHingeAreaShift

/-! The three selected physical geodesic lengths are squared with their
actual mesh scaling. The corresponding proper hinge area perturbation
comes from a proved strict Gram estimate, not supplied as an action error. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set GeodesicBVP GeodesicParamJet RegisteredHingeArea
noncomputable section

variable {ι P E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def actualGeodesicTriangleArea (W : ι→UniformChart P E) (p : P) (side : Fin 3→ι) : ℝ :=
  triangleArea (fun j => (W (side j)).physicalEnergy p)

theorem actualGeodesicTriangleArea_eq (W : ι→UniformChart P E) (p : P) (side : Fin 3→ι)
    (a : ℝ) (hscale : ∀ i, |(W i).scale p|=a) :
    actualGeodesicTriangleArea W p side=
      triangleArea (fun i => a^2*trueGeodesicLengthVector W p (side i)) := by
  unfold actualGeodesicTriangleArea
  congr 1
  funext i
  have he : ((W (side i)).scale p)^2=a^2 := by rw [←hscale (side i),sq_abs]
  rw [(W (side i)).physicalEnergy_eq_scaled,he]
  rfl

theorem trueGeodesicLengthVector_near_flat (W : ι→UniformChart P E) (p : P)
    (H : ∀ i,MetricTubeBounds (W i) p)
    (base flat affinePart rem : ι→ℝ)
    (a r tubeC metricM Aff Ref Rem : ℝ)
    (ha : 0≤a) (hr : 0≤r) (hC : 0≤tubeC) (hM : 0≤metricM)
    (hAff : 0≤Aff) (hRef : 0≤Ref) (hRem : 0≤Rem)
    (ha_small : a≤1) (ha_r : a≤r)
    (hscale : ∀ i, |(W i).scale p|=a) (hmetric : ∀ i,(H i).M≤metricM)
    (hκ : ∀ i,(H i).κ≤tubeC*r)
    (hStraight : trueStraightLengthVector W p=base+affinePart+rem)
    (affineSize : ‖affinePart‖≤Aff*a*r) (constantsNear : ‖base-flat‖≤Ref*r^2)
    (tailSize : ‖rem‖≤Rem*a^2) :
    ‖trueGeodesicLengthVector W p-flat‖ ≤ (Ref+Aff+Rem+(metricM+4)*tubeC^2)*r^2 := by
  let G := (metricM+4)*tubeC^2
  have hG : 0≤G := by dsimp [G]; positivity
  have hAff' : Aff*a*r≤Aff*r^2 := by
    nlinarith [mul_nonneg (mul_nonneg hAff hr) (sub_nonneg.mpr ha_r)]
  have hRem' : Rem*a^2≤Rem*r^2 := by
    nlinarith [mul_nonneg (mul_nonneg hRem (add_nonneg hr ha)) (sub_nonneg.mpr ha_r)]
  have hPath' : G*a^2*r^2≤G*r^2 := by
    have ha₂ : a^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha_small) (add_nonneg ha zero_le_one)]
    nlinarith [mul_nonneg (mul_nonneg hG (sq_nonneg r)) (sub_nonneg.mpr ha₂)]
  have hClose := actualPathErrors_bound W p H a r tubeC metricM hr hC hM hscale hmetric hκ
  rw [trueGeodesicLengthVector_eq,hStraight]
  have he : base+affinePart+rem+actualPathErrors W p-flat=
      (base-flat)+affinePart+rem+actualPathErrors W p := by abel
  rw [he]
  calc
    _ ≤ ‖base-flat‖+‖affinePart‖+‖rem‖+‖actualPathErrors W p‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ Ref*r^2+Aff*r^2+Rem*r^2+G*r^2 :=
      add_le_add (add_le_add (add_le_add constantsNear (affineSize.trans hAff')) (tailSize.trans hRem'))
        (hClose.trans hPath')
    _ = _ := by dsimp [G]; ring

theorem actualGeodesicTriangleArea_shift (W : ι→UniformChart P E) (p : P) (side : Fin 3→ι)
    (flat : ι→ℝ) (a r M D γ : ℝ) (hM : 0≤M) (hγ : 0<γ)
    (hscale : ∀ i, |(W i).scale p|=a)
    (hg : γ≤gramDet (fun i => trueGeodesicLengthVector W p (side i)))
    (hf : γ≤gramDet (fun i => flat (side i)))
    (hd : ∀ i,|trueGeodesicLengthVector W p (side i)|≤M) (he : ∀ i,|flat (side i)|≤M)
    (hclose : ‖trueGeodesicLengthVector W p-flat‖≤D*r^2) :
    |actualGeodesicTriangleArea W p side-triangleArea (fun i => a^2*flat (side i))|≤
      ((13/2)*M*D/(4*Real.sqrt γ))*a^2*r^2 := by
  rw [actualGeodesicTriangleArea_eq W p side a hscale]
  exact hingeArea_scale_sub_order_two _ _ a r M D γ hM hγ hg hf hd he
    (fun i => (norm_le_pi_norm (trueGeodesicLengthVector W p-flat) (side i)).trans hclose)

end
end SAQG.Sections.Gravity.GeodesicRescaled
