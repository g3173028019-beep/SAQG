import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Exact positive-measure moves to the Källén opening coordinate
and then to the fixed Abel coordinate. -/
namespace SAQG.Release.AbelTransport
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000

def openingDensity (A D W : ℝ → ℝ) (T y : ℝ) : ℝ :=
  if y ∈ Ioo (A 0) (A T) then
    W (Function.invFunOn A (Icc 0 T) y)/D (Function.invFunOn A (Icc 0 T) y)
  else 0

/-- The true strictly monotone threshold is the physical change of
variables. The original load weight is divided by the actual positive
threshold derivative, not by a coordinate Jacobian fitted after the fact. -/
theorem monotone_opening_change (A D W : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hC : ContinuousOn A (Icc 0 T)) (hS : StrictMonoOn A (Icc 0 T))
    (hD : ∀ t ∈ Ioo (0:ℝ) T, HasDerivAt A (D t) t)
    (hpos : ∀ t ∈ Ioo (0:ℝ) T, 0 < D t)
    (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (W t)*g (A t)) =
      ∫⁻ y in Ioo (A 0) (A T), ENNReal.ofReal (openingDensity A D W T y)*g y := by
  let u := fun y => ENNReal.ofReal (openingDensity A D W T y)*g y
  have hImg := hC.image_Ioo_of_strictMonoOn hT.le hS
  rw [← hImg,lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (f := A) (f' := D) measurableSet_Ioo (fun t ht => (hD t ht).hasDerivWithinAt)
    (hS.mono (Ioo_subset_Icc_self : Ioo (0:ℝ) T ⊆ Icc 0 T)).monotoneOn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hti : t ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self ht
  have hA : A t ∈ Ioo (A 0) (A T) := by
    rw [← hImg]
    exact mem_image_of_mem A ht
  have he := hS.injOn.leftInvOn_invFunOn hti
  rw [openingDensity,ite_eq_left hA,he,← mul_assoc,← ENNReal.ofReal_mul (hpos t ht).le]
  congr 2
  field_simp [(hpos t ht).ne']

/-- Reflect and translate at fixed probe energy, moving the upper cut
to zero in the positive integral. -/
theorem reflected_opening_change (s R : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioo (s-R) s, f y) = ∫⁻ u in Ioo (0:ℝ) R, f (s-u) := by
  let A := fun u : ℝ => s-u
  have hImg : A '' Ioo (0:ℝ) R = Ioo (s-R) s := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨by dsimp [A]; linarith [hu.2],by dsimp [A]; linarith [hu.1]⟩
    · intro hy
      exact ⟨s-y,⟨by linarith [hy.2],by linarith [hy.1]⟩,by dsimp [A]; ring⟩
  rw [← hImg,lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    (f := A) (f' := fun _ => (-1:ℝ)) measurableSet_Ioo]
  · simp [A]
  · intro u _
    exact ((hasDerivAt_id u).const_sub s).hasDerivWithinAt
  · intro x _ y _ hxy
    dsimp [A]
    linarith

#print axioms monotone_opening_change
#print axioms reflected_opening_change

end
end SAQG.Release.AbelTransport
