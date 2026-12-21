import Dynamics.ShearCommutingPrintedDensity
import Dynamics.ShearCommutingDensityTail

/-! Whole actual diagonal clamped high limit, with one positive term
for each original internal level (the printed mixed spectral density). -/
namespace SAQG.Full.Dynamics
open Filter
open scoped Topology BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem actual_printed_commuting_clamped_tail (m : ι→ℝ) (M x a b : ℝ)
    (A : 0≤a) (B : 0≤b) (H : ∀ i,0<m i+x) :
    Tendsto (printedCommutingRho m M x a b) atTop (𝓝 ((Fintype.card ι:ℝ)*M*a*b/(8*Real.pi))) := by
  let g (i : ι) (s : ℝ) := (M/(8*Real.pi))*
    (∫ u in (0:ℝ)..a, ∫ v in (0:ℝ)..b, commutingDensityElement s (m i+x+u+v))
  have V (i : ι) : Tendsto (g i) atTop (𝓝 (M*a*b/(8*Real.pi))) :=
    commuting_each_physical_level_density_tail M (m i+x) a b (H i) A B
  have W := tendsto_finsetSum Finset.univ (fun i (_ : i∈Finset.univ)=>V i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at W
  rw [show (Fintype.card ι:ℝ)*(M*a*b/(8*Real.pi))=(Fintype.card ι:ℝ)*M*a*b/(8*Real.pi) by ring] at W
  apply W.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
  unfold g printedCommutingRho
  rw [←Finset.mul_sum]
  exact actual_commuting_density_all_levels m M s x a b S A B

#print axioms actual_printed_commuting_clamped_tail
end
end SAQG.Full.Dynamics
