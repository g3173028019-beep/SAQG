import Gravity.QuietCompactPullback
import Quantum.CompactBody

/-! The quiet product metric uses the logarithmic derivative of the very
three-factor SU(3) path in §9. No new norm or loose identifying axiom is used. -/
namespace SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.CompactReference
noncomputable section

theorem quiet_metric_with_actual_field
    (κ k θ S0 d a b η x y ell Zc zbar : ℝ) (v : Tangent)
    (hκ : 0 < κ) (ha : a ≠ 0)
    (haC : a^2=κ*k^2*(1+Real.cos θ))
    (hdC : d^2=3*κ/2) (hab : a^2+b^2=1)
    (hB : 0 < S S0 x^2-d^2)
    (hx : 0 ≤ 1-(B₁ S0 d x)^2-(f₁ S0 d x)^2) :
    let u := quietComponents a b η d (B S0 d x) (B₁ S0 d x) (f₁ S0 d x) (Z₁ S0 d x) y v
    let fs := (f₁ S0 d x+Z₁ S0 d x)*v.x/Real.sqrt 2
    let dz := v.z+b*fs/a
    let dZ := u.2.2.2.2.1
    let U := fun s : ℝ => referenceCompact κ k (y+v.y*s) (Zc+dZ*s) (zbar+dz*s) θ 0;
    (-u.1^2+(-Real.sin ell*u.2.1)^2+(Real.cos ell*u.2.1)^2+u.2.2.1^2+u.2.2.2.1^2+
      normSq κ (referenceRotatedLeft κ k y Zc zbar θ 0 (opVelocity U 0))) =
      -v.t^2+v.z^2+v.x^2+(S S0 x)^2*v.y^2 := by
  dsimp only
  let u := quietComponents a b η d (B S0 d x) (B₁ S0 d x) (f₁ S0 d x) (Z₁ S0 d x) y v
  let fs := (f₁ S0 d x+Z₁ S0 d x)*v.x/Real.sqrt 2
  let dz := v.z+b*fs/a
  let dZ := u.2.2.2.2.1
  have H := actual_combined_reference_line κ k y Zc zbar θ 0 v.y dZ dz 0 0 hκ
  have H' := compact_line_element κ k y zbar θ 0 v.y dZ dz 0 0 hκ
  have e : normSq κ (referenceRotatedLeft κ k y Zc zbar θ 0
      (opVelocity (fun s : ℝ => referenceCompact κ k (y+v.y*s) (Zc+dZ*s) (zbar+dz*s) θ 0) 0)) =
      normSq κ (compactCurrent κ k y zbar θ 0 v.y dZ dz 0 0) := by
    simpa only [zero_mul,add_zero,mul_zero] using H.trans H'.symm
  rw [e]
  exact quiet_metric_with_compact_current κ k θ S0 d a b η x y ell zbar v hκ ha haC hdC hab hB hx

#print axioms quiet_metric_with_actual_field

end
end SAQG.Sections.Gravity.QuietMaterialReference
