import Quantum.SupportBridge
import Dynamics.Spectral

/-! The shear and charge lane consumes the actual list of support eigenlevels.
This conversion never aggregates or drops coincident/zero-weight labels. -/

open scoped BigOperators
namespace SAQG.Quantum

open SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι]

private theorem total_map_eq_sum_list {α β : Type*} (xs : List α) (h : α → β) (f : β → ℝ) :
    SAQG.Full.Dynamics.total (xs.map h) f = (xs.map fun x => f (h x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,List.map_cons,List.sum_cons,ih]

private noncomputable def inventory (ι : Type*) [Fintype ι] : List ι :=
  (Finset.univ : Finset ι).val.toList

private theorem total_inventory {β : Type*} (h : ι → β) (f : β → ℝ) :
    SAQG.Full.Dynamics.total ((inventory ι).map h) f = ∑ i, f (h i) := by
  rw [total_map_eq_sum_list, inventory, Multiset.sum_map_toList]
  rfl

noncomputable def SpectralPort.level (s : SpectralPort ι) (i : ι) : Level ℝ :=
  ⟨s.mass i, s.p i, s.positive i, s.p_nonneg i⟩

noncomputable def SpectralPort.dynamics (s : SpectralPort ι) : Support ℝ :=
  ⟨(inventory ι).map s.level, by rw [total_inventory]; exact s.p_unit⟩

theorem SpectralPort.dynamics_alpha (s : SpectralPort ι) (l : ℝ) :
    SAQG.Full.Dynamics.alpha s.dynamics l = s.alpha l := by
  unfold SAQG.Full.Dynamics.alpha SpectralPort.alpha
  change total ((inventory ι).map s.level) (alphaPart l) = _
  rw [total_inventory]
  rfl

theorem SpectralPort.dynamics_beta (s : SpectralPort ι) (l : ℝ) :
    SAQG.Full.Dynamics.beta s.dynamics l = s.beta l := by
  unfold SAQG.Full.Dynamics.beta SpectralPort.beta
  change total ((inventory ι).map s.level) (betaPart l) = _
  rw [total_inventory]
  rfl

theorem SpectralPort.dynamics_T (s : SpectralPort ι) (l : ℝ) :
    portResponse s.dynamics l = s.T l := by
  rw [portResponse, s.dynamics_alpha, s.dynamics_beta, SpectralPort.T]

theorem SpectralPort.dynamics_w (s : SpectralPort ι) (i : ι) :
    portWeight s.dynamics (s.level i) = s.w i := by
  unfold portWeight SpectralPort.w
  change 2*total ((inventory ι).map s.level) (fun j => pairWeight (s.level i) j) = _
  rw [total_inventory, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold pairWeight SpectralPort.level
  ring

theorem SpectralPort.dynamics_moment (s : SpectralPort ι) (l : ℝ) (n : ℕ) :
    guideMom s.dynamics l n = s.moment n l := by
  unfold guideMom SpectralPort.moment
  change total ((inventory ι).map s.level)
    (fun i => portWeight s.dynamics i * ((l+i.mass^2)⁻¹)^n) = _
  rw [total_inventory]
  apply Finset.sum_congr rfl
  intro j _
  rw [s.dynamics_w]
  rfl

theorem SpectralPort.dynamics_gap (s : SpectralPort ι) (δ : ℝ)
    (h : ∀ i, δ ≤ s.mass i^2) : ∀ j ∈ s.dynamics.levels, δ ≤ j.mass^2 := by
  intro j hj
  change j ∈ List.map s.level (inventory ι) at hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  exact h i

end SAQG.Quantum
