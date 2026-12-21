import Gravity.Section27Einstein
import Gravity.Section27ClosedPulse
import Gravity.Section27Flux

/-! End-to-end use of the original chart curvature and actual finite
area average. The global geometric assumption is addressed directly:
the scalar area integral has an oriented rectangle-atlas representation
with matching real conormal fluxes, not that its mean Laplacian is zero. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_complete_local_tensor_reduction (D : Fields) (F : ℝ)
    (ρ P : Point→ℝ) (p : Point)
    (quiet : ρ p=2*F*quietGaussian D p)
    (intrinsic : ∀ i j, screenRicci D p i j=quietGaussian D p*D.h p.xy i j) :
    (∀ i j, fieldEquation D F ρ P p i j) ↔
      -4*F*D.A p.u*accel D p-F*screenLaplacian D p=P p := by
  constructor
  · intro h
    exact (original_actual_screened_profile D F ρ P p quiet).1 (h 0 0)
  · intro h i j
    have h00 := (original_actual_screened_profile D F ρ P p quiet).2 h
    have h0r : fieldEquation D F ρ P p 0 1 := by
      unfold fieldEquation
      rw [actual_einstein_axial D p 0 1 (by decide) (by decide),actual_ricci_upper_r]
      simp [materialStress,pulseStress,quiet] <;> ring
    have hr0 : fieldEquation D F ρ P p 1 0 := by
      unfold fieldEquation
      rw [actual_einstein_axial D p 1 0 (by decide) (by decide),actual_ricci_lower_r]
      simp [materialStress,pulseStress,quiet] <;> ring
    have hrr : fieldEquation D F ρ P p 1 1 := by
      unfold fieldEquation
      rw [actual_einstein_axial D p 1 1 (by decide) (by decide),actual_ricci_lower_r]
      simp [materialStress,pulseStress,metric,Fin.ext_iff]
    have hss (i j : SIndices) : fieldEquation D F ρ P p (liftIndex i) (liftIndex j) := by
      unfold fieldEquation
      rw [actual_einstein_screen D p i j (intrinsic i j)]
      fin_cases i <;> fin_cases j <;>
        simp [materialStress,pulseStress,liftIndex,Fin.ext_iff]
    have hx (i : SIndices) : fieldEquation D F ρ P p 0 (liftIndex i) := by
      unfold fieldEquation einstein
      rw [(actual_ricci_mixed D p i).1]
      fin_cases i <;> simp [metric,materialStress,pulseStress,liftIndex,Fin.ext_iff]
    have hy (i : SIndices) : fieldEquation D F ρ P p (liftIndex i) 0 := by
      unfold fieldEquation einstein
      rw [(actual_ricci_mixed D p i).2]
      fin_cases i <;> simp [metric,materialStress,pulseStress,liftIndex,Fin.ext_iff]
    have hxr (i : SIndices) : fieldEquation D F ρ P p 1 (liftIndex i) := by
      unfold fieldEquation einstein
      rw [actual_ricci_lower_r]
      fin_cases i <;> simp [metric,materialStress,pulseStress,liftIndex,Fin.ext_iff]
    have hyr (i : SIndices) : fieldEquation D F ρ P p (liftIndex i) 1 := by
      unfold fieldEquation einstein
      rw [actual_ricci_upper_r]
      fin_cases i <;> simp [metric,materialStress,pulseStress,liftIndex,Fin.ext_iff]
    have classify : ∀ k : Indices, k=0 ∨ k=1 ∨
        k=liftIndex (0:SIndices) ∨ k=liftIndex (1:SIndices) := by decide
    rcases classify i with rfl | rfl | rfl | rfl
    · rcases classify j with rfl | rfl | rfl | rfl
      · exact h00
      · exact h0r
      · exact hx 0
      · exact hx 1
    · rcases classify j with rfl | rfl | rfl | rfl
      · exact hr0
      · exact hrr
      · exact hxr 0
      · exact hxr 1
    · rcases classify j with rfl | rfl | rfl | rfl
      · exact hy 0
      · exact hyr 0
      · exact hss 0 0
      · exact hss 0 1
    · rcases classify j with rfl | rfl | rfl | rfl
      · exact hy 1
      · exact hyr 1
      · exact hss 1 0
      · exact hss 1 1

theorem original_actual_finitely_sewn_closed_pulse {X I : Type}
    [MeasurableSpace X] [Fintype I] (μ : Measure X) [IsFiniteMeasure μ] (hμ : 0<quietArea μ)
    (D : X→Fields) (p : X→Point) (A : ℝ→ℝ) (u F : ℝ)
    (ρ P : X→Point→ℝ) (commonA : ∀ x, (D x).A=A) (commonU : ∀ x, (p x).u=u)
    (quiet : ∀ x, ρ x (p x)=2*F*quietGaussian (D x) (p x))
    (law : ∀ x, fieldEquation (D x) F (ρ x) (P x) (p x) 0 0)
    (hLap : Integrable (fun x=>screenLaplacian (D x) (p x)) μ)
    (tiles : I→FluxBox)
    (atlas : (∫ x,screenLaplacian (D x) (p x) ∂μ)=∑ i,(tiles i).integralDiv)
    (seam : (I×Fin 4) ≃ (I×Fin 4))
    (cancel : ∀ e : I×Fin 4,(tiles (seam e).1).face (seam e).2=-(tiles e.1).face e.2) :
    -4*F*A u*deriv (deriv A) u=quietMean μ (fun x=>P x (p x)) ∧
    ∀ x,-F*screenLaplacian (D x) (p x)=P x (p x)-quietMean μ (fun y=>P y (p y)) := by
  have hFlux : (∫ x,screenLaplacian (D x) (p x) ∂μ)=0 := by
    rw [atlas,actual_sewn_closed_flux tiles seam cancel]
  refine actual_closed_screen_split μ hμ F (A u) (deriv (deriv A) u)
    (fun x=>P x (p x)) (fun x=>screenLaplacian (D x) (p x)) hLap hFlux ?_
  intro x
  have h := (original_actual_screened_profile (D x) F (ρ x) (P x) (p x) (quiet x)).1 (law x)
  simpa only [accel,commonA x,commonU x] using h

#print axioms actual_complete_local_tensor_reduction
#print axioms original_actual_finitely_sewn_closed_pulse
end SAQG.Full.Gravity.ProductScreen
