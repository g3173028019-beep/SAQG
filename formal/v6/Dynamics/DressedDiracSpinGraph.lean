import Dynamics.DressedMountMatterGraph

/-! Finite axial one-body Dirac graph in the genuine signed-mass
eigenframe. Both spinors are constructed, normalized, and satisfy
the original real (2	imes2) Hamiltonian eigen-equations. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1200000

def mountedDiracBlock (k μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![k, μ; μ, -k]

def mountedDiracE (k μ : ℝ) : ℝ := Real.sqrt (k^2+μ^2)

def mountedDiracNorm (k μ : ℝ) : ℝ :=
  Real.sqrt ((mountedDiracE k μ+k)^2+μ^2)

def mountedDiracPlusRaw (k μ : ℝ) : Fin 2→ℝ :=
  ![mountedDiracE k μ+k, μ]

def mountedDiracMinusRaw (k μ : ℝ) : Fin 2→ℝ :=
  ![-μ, mountedDiracE k μ+k]

def mountedDiracPlus (k μ : ℝ) : Fin 2→ℝ :=
  (mountedDiracNorm k μ)⁻¹ • mountedDiracPlusRaw k μ

def mountedDiracMinus (k μ : ℝ) : Fin 2→ℝ :=
  (mountedDiracNorm k μ)⁻¹ • mountedDiracMinusRaw k μ

theorem mounted_dirac_energy_square (k μ : ℝ) : (mountedDiracE k μ)^2=k^2+μ^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem mounted_dirac_norm_positive (k μ : ℝ) (hμ : μ≠0) : 0<mountedDiracNorm k μ :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hμ))

private theorem mounted_dirac_plus_raw_eigen (k μ : ℝ) :
    mountedDiracBlock k μ *ᵥ mountedDiracPlusRaw k μ=
      mountedDiracE k μ • mountedDiracPlusRaw k μ := by
  have h:=mounted_dirac_energy_square k μ
  funext i
  fin_cases i <;>
    simp [mountedDiracBlock,mountedDiracPlusRaw,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two] <;>
    nlinarith only [h]

private theorem mounted_dirac_minus_raw_eigen (k μ : ℝ) :
    mountedDiracBlock k μ *ᵥ mountedDiracMinusRaw k μ=
      (-mountedDiracE k μ) • mountedDiracMinusRaw k μ := by
  have h:=mounted_dirac_energy_square k μ
  funext i
  fin_cases i <;>
    simp [mountedDiracBlock,mountedDiracMinusRaw,Matrix.mulVec_apply,dotProduct,Fin.sum_univ_two] <;>
    nlinarith only [h]

theorem finite_axial_dirac_spinors (k μ : ℝ) (hμ : μ≠0) :
    let U := mountedDiracPlus k μ
    let L := mountedDiracMinus k μ
    let H := mountedDiracBlock k μ
    let E := mountedDiracE k μ
    H *ᵥ U=E • U ∧ H *ᵥ L=(-E) • L ∧
    U ⬝ᵥ U=1 ∧ L ⬝ᵥ L=1 ∧ U ⬝ᵥ L=0 := by
  intro U L H E
  have hn : mountedDiracNorm k μ≠0 := (mounted_dirac_norm_positive k μ hμ).ne'
  have hq : (mountedDiracNorm k μ)^2=(mountedDiracE k μ+k)^2+μ^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold U mountedDiracPlus
    rw [Matrix.mulVec_smul,show H *ᵥ mountedDiracPlusRaw k μ=
      E • mountedDiracPlusRaw k μ from mounted_dirac_plus_raw_eigen k μ,smul_comm]
  · unfold L mountedDiracMinus
    rw [Matrix.mulVec_smul,show H *ᵥ mountedDiracMinusRaw k μ=
      (-E) • mountedDiracMinusRaw k μ from mounted_dirac_minus_raw_eigen k μ,smul_comm]
  · unfold U mountedDiracPlus
    rw [smul_dotProduct,dotProduct_smul]
    change (mountedDiracNorm k μ)⁻¹*((mountedDiracNorm k μ)⁻¹*
      (mountedDiracPlusRaw k μ ⬝ᵥ mountedDiracPlusRaw k μ))=1
    have hr : (mountedDiracPlusRaw k μ ⬝ᵥ mountedDiracPlusRaw k μ)=
        (mountedDiracNorm k μ)^2 := by
      rw [hq]
      simp [mountedDiracPlusRaw,dotProduct,Fin.sum_univ_two,pow_two]
    rw [hr]
    field_simp [hn]
  · unfold L mountedDiracMinus
    rw [smul_dotProduct,dotProduct_smul]
    change (mountedDiracNorm k μ)⁻¹*((mountedDiracNorm k μ)⁻¹*
      (mountedDiracMinusRaw k μ ⬝ᵥ mountedDiracMinusRaw k μ))=1
    have hr : (mountedDiracMinusRaw k μ ⬝ᵥ mountedDiracMinusRaw k μ)=
        (mountedDiracNorm k μ)^2 := by
      rw [hq]
      simp [mountedDiracMinusRaw,dotProduct,Fin.sum_univ_two,pow_two,add_comm]
    rw [hr]
    field_simp [hn]
  · unfold U L mountedDiracPlus mountedDiracMinus
    rw [smul_dotProduct,dotProduct_smul]
    have hr : (mountedDiracPlusRaw k μ ⬝ᵥ mountedDiracMinusRaw k μ)=0 := by
      simp [mountedDiracMinusRaw,mountedDiracPlusRaw,dotProduct,Fin.sum_univ_two]
      ring
    rw [hr]
    simp

def mountedDiracSignedSpinInsertion : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0,-Complex.I;Complex.I,0]

def mountedDiracSpinMatrixElement (u v : Fin 2→ℝ) : ℂ :=
  (fun a => (u a:ℂ)) ⬝ᵥ
    (mountedDiracSignedSpinInsertion *ᵥ (fun a => (v a:ℂ)))

theorem mounted_dirac_signed_spin_matrix_entry (u v : Fin 2→ℝ) :
    mountedDiracSpinMatrixElement u v=
      Complex.I*((u 1:ℂ)*(v 0:ℂ)-(u 0:ℂ)*(v 1:ℂ)) := by
  simp [mountedDiracSpinMatrixElement,mountedDiracSignedSpinInsertion,dotProduct,
    Matrix.mulVec_apply,Fin.sum_univ_two]
  ring

theorem mounted_dirac_no_diagonal_ground_force (u : Fin 2→ℝ) :
    mountedDiracSpinMatrixElement u u=0 := by
  rw [mounted_dirac_signed_spin_matrix_entry,mul_comm (u 1:ℂ) (u 0:ℂ),sub_self,mul_zero]

#print axioms finite_axial_dirac_spinors
#print axioms mounted_dirac_no_diagonal_ground_force
end SAQG.Full.Dynamics
