import Gravity.Section27QuietAreaCap
import Gravity.Section27AtlasGradientTrace

/-! The actual source cap metric gives a uniform inverse-form bound
in its original Cartesian chart. In particular this is not an
assumed ellipticity constant for an abstract atlas. -/
namespace SAQG.Full.Gravity.ProductScreen.LocalPoincare
open Set MeasureTheory intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Cofactor inverse of the actual cap's Cartesian metric. -/
def actualCapInverseEnergy (z p : ℝ×ℝ) : ℝ :=
  dirichletQuad
    (concreteCapMetric z capE₁ capE₁/concreteCapAreaDet z)
    (-concreteCapMetric z capE₀ capE₁/concreteCapAreaDet z)
    (concreteCapMetric z capE₀ capE₀/concreteCapAreaDet z) p.1 p.2

def quarterTurn (p : ℝ×ℝ) : ℝ×ℝ := (-p.2,p.1)

theorem actual_cap_area_det_positive (z : ℝ×ℝ) : 0<concreteCapAreaDet z :=
  Real.sqrt_pos.mp ((show (0:ℝ)<1/2 by norm_num).trans_le (actual_cartesian_cap_area_weight_bounds z).1)

theorem actual_cap_inverse_energy_rotated (z p : ℝ×ℝ) :
    actualCapInverseEnergy z p=
      concreteCapMetric z (quarterTurn p) (quarterTurn p)/concreteCapAreaDet z := by
  have hdet := (actual_cap_area_det_positive z).ne'
  unfold actualCapInverseEnergy dirichletQuad
  field_simp [hdet]
  by_cases hz : cornerNormSq z=0
  · simp [concreteCapMetric,hz,capE₀,capE₁,quarterTurn,flatDot]
    ring
  · simp [concreteCapMetric,hz,capE₀,capE₁,quarterTurn,radialForm,angularForm]
    ring

#print axioms actual_cap_area_det_positive
#print axioms actual_cap_inverse_energy_rotated
end
end SAQG.Full.Gravity.ProductScreen.LocalPoincare
