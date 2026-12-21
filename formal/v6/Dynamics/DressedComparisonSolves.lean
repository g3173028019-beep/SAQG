import Dynamics.DressedLoadedGram
import Dynamics.DressedControlSystem

/-! The literal projected upper leg solves the manuscript's positive
ordered-pair comparison, and its doubled work is exactly the already
computed two-leg Gram. No minimized potential is added. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1350000
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def loadedPairIncident (S : SpectralPort ι) : Matrix (ι×κ) κ ℝ :=
  fun ij j => if ij.2=j then S.column ij.1 else 0

def loadedFirstProjectedLeg (S : SpectralPort ι) (b : κ→ℝ) : Matrix (ι×κ) κ ℝ :=
  fun ij j => if ij.2=j then (fluxProjection (S.mass ij.1) (b j) (S.column ij.1) 0).1 else 0

theorem loaded_first_leg_entry_exact (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j)
    (i : ι) (j k : κ) :
    loadedFirstProjectedLeg S b (i,k) j =
      if k=j then b j*S.column i/(S.mass i+b j) else 0 := by
  unfold loadedFirstProjectedLeg
  rw [(fluxProjection_incident_work (S.mass i) (b j) (S.column i)
    (S.positive i) (hb j)).1]

private theorem loaded_pair_diagonal_sum (S : SpectralPort ι) (b : κ→ℝ) :
    loadedPairImpedance (diagonal S.mass) (diagonal b) =
    diagonal (fun ij : ι×κ => S.mass ij.1+b ij.2) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases hi : i=j <;> by_cases hj : u=v <;>
    simp [loadedPairImpedance,Matrix.kronecker_apply,Matrix.diagonal_apply,Matrix.one_apply,hi,hj]

theorem actual_loaded_pair_upper_solve (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    loadedPairImpedance (diagonal S.mass) (diagonal b)*loadedFirstProjectedLeg S b =
      ((1:Matrix ι ι ℝ) ⊗ₖ diagonal b)*loadedPairIncident (κ:=κ) S := by
  rw [loaded_pair_diagonal_sum,←Matrix.diagonal_one,Matrix.diagonal_kronecker_diagonal]
  ext ⟨i,j⟩ k
  rw [Matrix.diagonal_mul,Matrix.diagonal_mul,loaded_first_leg_entry_exact S b hb]
  simp only [Pi.one_apply,one_mul,loadedPairIncident]
  by_cases h : j=k
  · subst k
    simp only [ite_true]
    field_simp [(add_pos (S.positive i) (hb j)).ne']
    <;> ring
  · simp [h]

theorem actual_loaded_upper_solve_work_gram (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    (2:ℝ) • ((loadedPairIncident (κ:=κ) S)ᵀ*loadedFirstProjectedLeg S b)=
      (loadedFluxComparison S b)ᵀ*loadedFluxComparison S b := by
  rw [actual_loaded_flux_gram S b hb]
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply]
  by_cases h : i=j
  · subst j
    rw [Matrix.diagonal_apply_eq,dressedFluxScale,dressedPhi,mul_assoc (2:ℝ)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single i]
    · rw [loaded_first_leg_entry_exact S b hb]
      simp [loadedPairIncident,SpectralPort.p]
      ring
    · intro j _ hj
      simp [loadedPairIncident,hj]
    · simp
  · rw [Matrix.diagonal_apply_ne _ h]
    have ha : (∑ k,∑ t, loadedPairIncident (κ:=κ) S (k,t) i*loadedFirstProjectedLeg S b (k,t) j)=0 := by
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro t _
      rw [loaded_first_leg_entry_exact S b hb]
      by_cases ht : t=i
      · subst t
        simp [loadedPairIncident,h]
      · simp [loadedPairIncident,ht]
    rw [ha,mul_zero]

theorem actual_loaded_positive_readout_control_square (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    dressedFluxRoot S b*dressedFluxRoot S b=
      (2:ℝ) • ((loadedPairIncident (κ:=κ) S)ᵀ*loadedFirstProjectedLeg S b) := by
  rw [actual_loaded_flux_root_square S b hb,actual_loaded_upper_solve_work_gram S b hb]

#print axioms actual_loaded_pair_upper_solve
#print axioms actual_loaded_upper_solve_work_gram
#print axioms actual_loaded_positive_readout_control_square
end SAQG.Full.Dynamics
