import Release.RecordMassGraph

/-! The checked physical multiplication graphs also form closed linear
subspaces. This allows their Hilbert-space graph completion without a
fresh algebraic assumption on the unbounded domain. -/
namespace SAQG.Release.RecordMassGraph
open Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 850000
variable {α : Type*} [MeasurableSpace α]

def multiplicationSubmodule (μ : Measure α) (c : α → ℂ) : Submodule ℂ (H μ × H μ) where
  carrier := multiplicationGraph μ c
  zero_mem' := by
    change ∀ᵐ t ∂μ, (0 : H μ) t=c t*(0 : H μ) t
    filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=μ)] with t ht
    rw [ht, Pi.zero_apply, mul_zero]
  add_mem' := by
    rintro ⟨f,g⟩ ⟨u,v⟩ hfg huv
    change ∀ᵐ t ∂μ, g t=c t*f t at hfg
    change ∀ᵐ t ∂μ, v t=c t*u t at huv
    change ∀ᵐ t ∂μ, (g+v) t=c t*(f+u) t
    filter_upwards [hfg,huv,Lp.coeFn_add g v,Lp.coeFn_add f u] with t h₁ h₂ h₃ h₄
    rw [h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,mul_add]
  smul_mem' := by
    rintro a ⟨f,g⟩ hfg
    change ∀ᵐ t ∂μ, g t=c t*f t at hfg
    change ∀ᵐ t ∂μ, (a • g) t=c t*(a • f) t
    filter_upwards [hfg,Lp.coeFn_smul a g,Lp.coeFn_smul a f] with t h₁ h₂ h₃
    rw [h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁,smul_eq_mul,smul_eq_mul]
    ring

theorem multiplicationSubmodule_closed (μ : Measure α) (c : α → ℂ) :
    IsClosed (↑(multiplicationSubmodule μ c) : Set (H μ × H μ)) :=
  multiplicationGraph_closed μ c

abbrev D (ν σ : Measure ℝ) := H ν × (H σ × H σ)

def physicalShiftLinear (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ) :
    D ν σ →L[ℂ] D ν σ :=
  let f₁ := ContinuousLinearMap.fst ℂ (H σ) (H σ)
  let f₂ := ContinuousLinearMap.snd ℂ (H σ) (H σ)
  let ψ := (innerSL ℂ v.1).comp f₁+(innerSL ℂ v.2).comp f₂
  let rest := ContinuousLinearMap.snd ℂ (H ν) (H σ × H σ)
  ((ContinuousLinearMap.fst ℂ (H ν) (H σ × H σ))+
    ((ψ.comp rest).smulRight z)).prod rest

theorem physicalShiftLinear_apply (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ)
    (x : D ν σ) :
    physicalShiftLinear ν σ z v x = physicalShift ν σ z v x := rfl

theorem physicalShiftLinear_inv (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ)
    (x : D ν σ) :
    physicalShiftLinear ν σ (-z) v (physicalShiftLinear ν σ z v x) = x := by
  rw [physicalShiftLinear_apply,physicalShiftLinear_apply]
  simp [physicalShift,smul_neg]

private def fstMap (ν σ : Measure ℝ) : D ν σ →ₗ[ℂ] H ν :=
  LinearMap.fst ℂ (H ν) (H σ × H σ)
private def leftMap (ν σ : Measure ℝ) : D ν σ →ₗ[ℂ] H σ :=
  (LinearMap.fst ℂ (H σ) (H σ)).comp (LinearMap.snd ℂ (H ν) (H σ × H σ))
private def rightMap (ν σ : Measure ℝ) : D ν σ →ₗ[ℂ] H σ :=
  (LinearMap.snd ℂ (H σ) (H σ)).comp (LinearMap.snd ℂ (H ν) (H σ × H σ))

def diagonalEnergySubmodule (ν σ : Measure ℝ) : Submodule ℂ (D ν σ × D ν σ) :=
  let w : ℝ → ℂ := fun t => (Real.sqrt t : ℂ)
  ((multiplicationSubmodule ν w).comap (LinearMap.prodMap (fstMap ν σ) (fstMap ν σ))) ⊓
  (((multiplicationSubmodule σ w).comap (LinearMap.prodMap (leftMap ν σ) (leftMap ν σ))) ⊓
   ((multiplicationSubmodule σ w).comap (LinearMap.prodMap (rightMap ν σ) (rightMap ν σ))))

theorem diagonalEnergySubmodule_closed (ν σ : Measure ℝ) :
    IsClosed (↑(diagonalEnergySubmodule ν σ) : Set (D ν σ × D ν σ)) :=
  diagonalEnergyGraph_closed ν σ

def shiftedEnergySubmodule (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ) :
    Submodule ℂ (D ν σ × D ν σ) :=
  (diagonalEnergySubmodule ν σ).comap
    (LinearMap.prodMap (physicalShiftLinear ν σ z v).toLinearMap LinearMap.id)

theorem shiftedEnergySubmodule_closed (ν σ : Measure ℝ) (z : H ν) (v : H σ × H σ) :
    IsClosed (↑(shiftedEnergySubmodule ν σ z v) : Set (D ν σ × D ν σ)) :=
  shifted_energy_graph_closed ν σ z v

#print axioms multiplicationSubmodule_closed
#print axioms physicalShiftLinear_apply
#print axioms physicalShiftLinear_inv
#print axioms diagonalEnergySubmodule_closed
#print axioms shiftedEnergySubmodule_closed
end
end SAQG.Release.RecordMassGraph
