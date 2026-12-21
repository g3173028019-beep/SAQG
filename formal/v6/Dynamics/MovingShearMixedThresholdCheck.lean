import Dynamics.MovingShearFirstOptical

/-! §30.2: the independent mixed-pair opening can read out the next
positive mass squared using only the first opening and its exact
partner threshold in the actual same-port spectrum. -/
namespace SAQG.Full.Dynamics.MovingShearMixedThresholdCheck
open SAQG.Quantum SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.MovingShearFirstOptical SAQG.Release.MeasuredFirstBranch
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def firstMixedThreshold (S : SpectralPort ι) (B : BaseFirstTwo S) (x : ℝ) (hx : 0≤x) : ℝ :=
  (Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass (secondIndex S B x hx)))^2

theorem original_independent_mixed_threshold_reads_second_mass (S : SpectralPort ι)
    (B : BaseFirstTwo S) (x a b : ℝ) (hx : 0≤x) :
    window S B x a b hx=min (edge S (x+min a b)) (firstMixedThreshold S B x hx) ∧
      (Real.sqrt (firstMixedThreshold S B x hx)-Real.sqrt (edge S x)/2)^2=
        (loadedPort S x hx).mass (secondIndex S B x hx) := by
  have ha : 0<lowest S x := by
    rw [lowest_eq S x hx]
    exact (loadedPort S x hx).positive (firstIndex S x hx)
  have hb : 0<(loadedPort S x hx).mass (secondIndex S B x hx) :=
    (loadedPort S x hx).positive _
  have hEdge : Real.sqrt (edge S x)/2=Real.sqrt (lowest S x) := by
    unfold edge
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt (4:ℝ)=2 by norm_num]
    ring
  refine ⟨rfl,?_⟩
  rw [hEdge,firstMixedThreshold,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity),
    add_sub_cancel_left,Real.sq_sqrt hb.le]

#print axioms original_independent_mixed_threshold_reads_second_mass
end
end SAQG.Full.Dynamics.MovingShearMixedThresholdCheck
