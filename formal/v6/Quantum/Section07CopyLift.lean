import Quantum.Section07GroundProjection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! §7 actual finite tensor-product realization of a copied guide. A
word assigns one local basis index to each guide, while a general state
is a complex amplitude on all such words (not a product state).
For a chosen guide, split a word into its local index and all other
indices; every local operator acts on each actual conditional amplitude.
An ancillary finite-dimensional register can likewise be included
among the unchanged indices. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace BigOperators
open WithLp
namespace SAQG.Quantum.Section07

section Lift
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (C : Type*) [Fintype C]

def componentLift (A : E →ₗ[ℂ] E) : (PiLp 2 fun _ : C=>E) →ₗ[ℂ] (PiLp 2 fun _ : C=>E) where
  toFun f := toLp 2 (fun i : C => A (f i))
  map_add' x y := by
    ext i
    exact A.map_add _ _
  map_smul' z x := by
    ext i
    exact A.map_smul _ _

omit [Fintype C] in
@[simp] theorem componentLift_apply (A : E →ₗ[ℂ] E) (f : PiLp 2 fun _ : C=>E) (i : C) :
    (componentLift C A f) i = A (f i) := rfl

theorem componentLift_inner (A : E →ₗ[ℂ] E) (f g : PiLp 2 fun _ : C=>E) :
    ⟪f,componentLift C A g⟫_ℂ=∑ i,⟪f i,A (g i)⟫_ℂ := by
  rw [PiLp.inner_apply]
  rfl

theorem componentLift_expectation (A : E →ₗ[ℂ] E) (f : PiLp 2 fun _ : C=>E) :
    measuredExpectation (componentLift C A) f=∑ i, measuredExpectation A (f i) := by
  unfold measuredExpectation
  rw [componentLift_inner]
  exact map_sum Complex.reCLM (fun i => ⟪f i,A (f i)⟫_ℂ) Finset.univ

private theorem lift_symmetric (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) :
    (componentLift C A).IsSymmetric := by
  intro f g
  rw [PiLp.inner_apply,componentLift_inner]
  exact Finset.sum_congr rfl (fun i _ => hA (f i) (g i))

/-- The same local measured source conditions hold on all joint
vectors, with arbitrary entanglement across the unchanged index. -/
def componentGroundSlot {Δ σ cK : ℝ} (S : GroundSlot (E:=E) Δ σ cK) (hσ : 0≤σ) :
    GroundSlot (E:=PiLp 2 fun _ : C=>E) Δ σ cK where
  Q := componentLift C S.Q
  excessEnergy := componentLift C S.excessEnergy
  meanSubtractedLever := componentLift C S.meanSubtractedLever
  Q_symmetric := lift_symmetric C S.Q S.Q_symmetric
  energy_symmetric := lift_symmetric C S.excessEnergy S.energy_symmetric
  lever_symmetric := lift_symmetric C S.meanSubtractedLever S.lever_symmetric
  Q_idempotent f := by ext i; exact S.Q_idempotent (f i)
  energy_ground g hg := by
    ext i
    exact S.energy_ground _ (congrArg (fun f : PiLp 2 fun _ : C=>E => f i) hg)
  energy_gap q hq := by
    rw [componentLift_expectation,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      S.energy_gap _ (congrArg (fun f : PiLp 2 fun _ : C=>E => f i) hq)
  lever_ground_centered g hg := by
    rw [componentLift_expectation]
    exact Finset.sum_eq_zero fun i _ =>
      S.lever_ground_centered _ (congrArg (fun f : PiLp 2 fun _ : C=>E => f i) hg)
  lever_ground_fluctuation g hg := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (mul_nonneg hσ (norm_nonneg _))
    rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have hh := S.lever_ground_fluctuation _ (congrArg (fun f : PiLp 2 fun _ : C=>E => f i) hg)
      rw [←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  lever_excited_form q hq := by
    rw [componentLift_expectation,componentLift_expectation,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      S.lever_excited_form _ (congrArg (fun f : PiLp 2 fun _ : C=>E => f i) hq))

end Lift

section Conjugation
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def conjugateGuideOperator (e : E ≃ₗᵢ[ℂ] F) (A : F →ₗ[ℂ] F) : E →ₗ[ℂ] E :=
  e.symm.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ e.toLinearEquiv.toLinearMap

@[simp] theorem conjugateGuideOperator_apply (e : E ≃ₗᵢ[ℂ] F)
    (A : F→ₗ[ℂ]F) (f : E) :
    e (conjugateGuideOperator e A f)=A (e f) := e.apply_symm_apply _

theorem conjugateGuideOperator_expectation (e : E ≃ₗᵢ[ℂ] F) (A : F→ₗ[ℂ]F) (f : E) :
    measuredExpectation (conjugateGuideOperator e A) f=measuredExpectation A (e f) := by
  unfold measuredExpectation
  rw [←e.inner_map_map,conjugateGuideOperator_apply]

private theorem conjugateSymmetric (e : E ≃ₗᵢ[ℂ] F)
    (A : F→ₗ[ℂ]F) (hA : A.IsSymmetric) : (conjugateGuideOperator e A).IsSymmetric := by
  intro f g
  rw [←e.inner_map_map,←e.inner_map_map f,conjugateGuideOperator_apply,conjugateGuideOperator_apply]
  exact hA _ _

def congrGroundSlot {Δ σ cK : ℝ} (e : E ≃ₗᵢ[ℂ] F) (S : GroundSlot (E:=F) Δ σ cK) :
    GroundSlot (E:=E) Δ σ cK where
  Q := conjugateGuideOperator e S.Q
  excessEnergy := conjugateGuideOperator e S.excessEnergy
  meanSubtractedLever := conjugateGuideOperator e S.meanSubtractedLever
  Q_symmetric := conjugateSymmetric e _ S.Q_symmetric
  energy_symmetric := conjugateSymmetric e _ S.energy_symmetric
  lever_symmetric := conjugateSymmetric e _ S.lever_symmetric
  Q_idempotent f := by
    apply e.injective
    simp only [conjugateGuideOperator_apply,S.Q_idempotent]
  energy_ground f hf := by
    apply e.injective
    rw [conjugateGuideOperator_apply,map_zero]
    apply S.energy_ground
    simpa only [conjugateGuideOperator_apply,map_zero] using congrArg e hf
  energy_gap f hf := by
    rw [conjugateGuideOperator_expectation,←e.norm_map f]
    apply S.energy_gap
    simpa only [conjugateGuideOperator_apply] using congrArg e hf
  lever_ground_centered f hf := by
    rw [conjugateGuideOperator_expectation]
    apply S.lever_ground_centered
    simpa only [conjugateGuideOperator_apply,map_zero] using congrArg e hf
  lever_ground_fluctuation f hf := by
    rw [←e.norm_map f,←e.norm_map (conjugateGuideOperator e S.meanSubtractedLever f),
      conjugateGuideOperator_apply]
    apply S.lever_ground_fluctuation
    simpa only [conjugateGuideOperator_apply,map_zero] using congrArg e hf
  lever_excited_form f hf := by
    rw [conjugateGuideOperator_expectation,conjugateGuideOperator_expectation]
    apply S.lever_excited_form
    simpa only [conjugateGuideOperator_apply] using congrArg e hf

end Conjugation

section Copies
variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N]

abbrev CopyWave (N ι : Type*) [Fintype N] [Fintype ι] := EuclideanSpace ℂ (N→ι)
abbrev ComplementLabels (j : N) := {k : N // k≠j}→ι

/-- Select physical copy j without discarding any other amplitudes. -/
def readCopy (j : N) :
    CopyWave N ι ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ComplementLabels (ι:=ι) j => EuclideanSpace ℂ ι) :=
  let C := ComplementLabels (ι:=ι) j
  let e : (N→ι) ≃ Σ _ : C,ι :=
    (Equiv.funSplitAt j ι).trans ((Equiv.prodComm ι C).trans (Equiv.sigmaEquivProd C ι).symm)
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : C) (_ : ι)=>ℂ))

def actualCopiedGroundSlot {Δ σ cK : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK) (hσ : 0≤σ) (j : N) :
    GroundSlot (E:=CopyWave N ι) Δ σ cK :=
  congrGroundSlot (readCopy j) (componentGroundSlot (ComplementLabels (ι:=ι) j) S hσ)

theorem original_actual_finite_copy_bound {Δ σ cK ε : ℝ}
    (S : GroundSlot (E:=EuclideanSpace ℂ ι) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK) (f : CopyWave N ι) (hf : ‖f‖=1)
    (hE : (∑ j,measuredExpectation (actualCopiedGroundSlot S hσ j).excessEnergy f)≤ε) :
    (∑ j, (⟪f,(actualCopiedGroundSlot S hσ j).Q f⟫_ℂ).re)≤ε/Δ ∧
      |∑ j,measuredExpectation (actualCopiedGroundSlot S hσ j).meanSubtractedLever f|≤
        2*σ*Real.sqrt ((Fintype.card N : ℝ)*ε/Δ)+cK*ε :=
  original_arbitrary_entangled_guide_bound (actualCopiedGroundSlot S hσ) hΔ hσ hK f hf hE

end Copies

#print axioms componentLift_inner
#print axioms componentLift_expectation
#print axioms componentGroundSlot
#print axioms actualCopiedGroundSlot
#print axioms original_actual_finite_copy_bound
end SAQG.Quantum.Section07
