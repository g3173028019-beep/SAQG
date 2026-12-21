import Gravity.QuietMaterialMark
import Quantum.CompactEuler

/-! The scalar quiet-reference metric consumed the concrete compact rate.
Here that rate is obtained from the manuscript's finite SU(3) field, not an
unrelated quadratic input. This is a quiet-reference identity, not the
subsequent evolving thirteen-dimensional material immersion. -/

namespace SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.CompactReference
noncomputable section

theorem quiet_metric_with_compact_current
    (κ k θ S0 d a b η x y ell zbar : ℝ) (v : Tangent)
    (hκ : 0 < κ) (ha : a ≠ 0)
    (haC : a^2=κ*k^2*(1+Real.cos θ))
    (hdC : d^2=3*κ/2) (hab : a^2+b^2=1)
    (hB : 0 < S S0 x^2-d^2)
    (hx : 0 ≤ 1-(B₁ S0 d x)^2-(f₁ S0 d x)^2) :
    let u := quietComponents a b η d (B S0 d x) (B₁ S0 d x) (f₁ S0 d x) (Z₁ S0 d x) y v
    let fs := (f₁ S0 d x+Z₁ S0 d x)*v.x/Real.sqrt 2
    let dzbar := v.z+(b*fs)/a;
    -u.1^2+(-Real.sin ell*u.2.1)^2+(Real.cos ell*u.2.1)^2+
      u.2.2.1^2+u.2.2.2.1^2+
      normSq κ (compactCurrent κ k y zbar θ 0 v.y u.2.2.2.2.1 dzbar 0 0)
      = -v.t^2+v.z^2+v.x^2+(S S0 x)^2*v.y^2 := by
  dsimp only
  rw [compact_line_element _ _ _ _ _ _ _ _ _ _ _ hκ]
  rw [← haC, ← hdC]
  have hz (fs : ℝ) : a^2*(v.z+b*fs/a)^2=(a*v.z+b*fs)^2 := by
    have H : a*(v.z+b*fs/a)=a*v.z+b*fs := by field_simp
    rw [← mul_pow, H]
  rw [hz]
  have H := actual_quiet_norm S0 d a b η x y ell v hab hB hx
  dsimp only [quietComponents] at H ⊢
  linear_combination H

#print axioms quiet_metric_with_compact_current
end
end SAQG.Sections.Gravity.QuietMaterialReference
