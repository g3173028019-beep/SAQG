import Release.RecordMassGraphSubmodule
import Release.RecordMassDomain

/-! The domain of the physical shifted three-channel energy graph is dense;
the graph has exactly one output for every domain element. -/
namespace SAQG.Release.RecordMassGraph
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 750000

def physicalShiftEquiv (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ) :
    D ν σ ≃L[ℂ] D ν σ where
  toLinearEquiv :=
    { toLinearMap := (physicalShiftLinear ν σ z v).toLinearMap
      invFun := physicalShiftLinear ν σ (-z) v
      left_inv := physicalShiftLinear_inv ν σ z v
      right_inv := fun x => by
        change physicalShiftLinear ν σ z v (physicalShiftLinear ν σ (-z) v x)=x
        simpa only [neg_neg] using physicalShiftLinear_inv ν σ (-z) v x }
  continuous_toFun := (physicalShiftLinear ν σ z v).continuous
  continuous_invFun := (physicalShiftLinear ν σ (-z) v).continuous

theorem diagonalEnergyDomain_dense (ν σ : Measure ℝ) :
    Dense {x : D ν σ | ∃ y, (x,y) ∈ diagonalEnergyGraph ν σ} := by
  let w : ℝ→ℂ := fun t => (Real.sqrt t : ℂ)
  have hw : Measurable w := by fun_prop
  have hν := multiplication_domain_dense ν w hw
  have hσ := multiplication_domain_dense σ w hw
  apply (hν.prod (hσ.prod hσ)).mono
  rintro ⟨x₁,x₂,x₃⟩ ⟨⟨y₁,h₁⟩,⟨y₂,h₂⟩,⟨y₃,h₃⟩⟩
  exact ⟨(y₁,y₂,y₃), h₁,h₂,h₃⟩

theorem shiftedEnergyDomain_dense (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ) :
    Dense {x : D ν σ | ∃ y, (x,y) ∈ shiftedEnergySubmodule ν σ z v} := by
  let B := physicalShiftEquiv ν σ z v
  let A := {x : D ν σ | ∃ y, (x,y) ∈ diagonalEnergyGraph ν σ}
  have h : Dense (B ⁻¹' A) :=
    (diagonalEnergyDomain_dense ν σ).preimage B.toHomeomorph.isOpenMap
  apply h.mono
  intro x hx
  change ∃ y, (physicalShiftLinear ν σ z v x,y) ∈ diagonalEnergyGraph ν σ at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,hy⟩

variable {α : Type*} [MeasurableSpace α]

theorem multiplicationGraph_single_valued (μ : Measure α) (c : α→ℂ)
    {x y w : H μ} (hy : (x,y) ∈ multiplicationGraph μ c)
    (hw : (x,w) ∈ multiplicationGraph μ c) : y=w := by
  change (y : α→ℂ) =ᵐ[μ] fun t => c t*x t at hy
  change (w : α→ℂ) =ᵐ[μ] fun t => c t*x t at hw
  exact Lp.ext (hy.trans hw.symm)

theorem shiftedEnergyGraph_single_valued (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ)
    {x y w : D ν σ} (hy : (x,y) ∈ shiftedEnergySubmodule ν σ z v)
    (hw : (x,w) ∈ shiftedEnergySubmodule ν σ z v) : y=w := by
  change (physicalShift ν σ z v x,y) ∈ diagonalEnergyGraph ν σ at hy
  change (physicalShift ν σ z v x,w) ∈ diagonalEnergyGraph ν σ at hw
  exact Prod.ext (multiplicationGraph_single_valued ν _ hy.1 hw.1)
    (Prod.ext (multiplicationGraph_single_valued σ _ hy.2.1 hw.2.1)
      (multiplicationGraph_single_valued σ _ hy.2.2 hw.2.2))

#print axioms diagonalEnergyDomain_dense
#print axioms shiftedEnergyDomain_dense
#print axioms shiftedEnergyGraph_single_valued
end
end SAQG.Release.RecordMassGraph
