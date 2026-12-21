import Dynamics.DressedMountMatterGraph
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Instances.Matrix

/-! At fixed Y the finite original axial Dirac block and complex scalar
have precisely the same absolute frequencies. The determinant proof
uses the actual complex signed mass, also at a singular held-Y setting. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {ν : Type*} [Fintype ν] [DecidableEq ν]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)

def heldFiniteDirac (L : Matrix ν ν ℂ) (k : ℝ) : Matrix (ν⊕ν) (ν⊕ν) ℂ :=
  Matrix.fromBlocks ((k:ℂ) • (1:Matrix ν ν ℂ)) Lᴴ L ((- (k:ℂ)) • (1:Matrix ν ν ℂ))

private theorem held_dirac_block_shift (L : Matrix ν ν ℂ) (k : ℝ) (z : ℂ) :
    heldFiniteDirac L k-z • (1:Matrix (ν⊕ν) (ν⊕ν) ℂ) =
      Matrix.fromBlocks (((k:ℂ)-z) • (1:Matrix ν ν ℂ)) Lᴴ L
        ((-(k:ℂ)-z) • (1:Matrix ν ν ℂ)) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> by_cases h : i=j <;>
    simp [heldFiniteDirac,Matrix.one_apply,h]

private theorem held_dirac_det_at_regular_shift (L : Matrix ν ν ℂ) (k : ℝ) (z : ℂ)
    (h : z≠-(k:ℂ)) :
    (heldFiniteDirac L k-z • (1:Matrix (ν⊕ν) (ν⊕ν) ℂ)).det =
      ((z^2-(k:ℂ)^2) • (1:Matrix ν ν ℂ)-Lᴴ*L).det := by
  let a := (k:ℂ)-z
  let b := -(k:ℂ)-z
  let T := Matrix.fromBlocks (b • (1:Matrix ν ν ℂ)) (-Lᴴ) (0:Matrix ν ν ℂ) 1
  let H := Matrix.fromBlocks (a • (1:Matrix ν ν ℂ)) Lᴴ L (b • (1:Matrix ν ν ℂ))
  let D : Matrix ν ν ℂ := (z^2-(k:ℂ)^2) • (1:Matrix ν ν ℂ)-Lᴴ*L
  rw [held_dirac_block_shift]
  change H.det=D.det
  have hb : b≠0 := sub_ne_zero.2 (Ne.symm h)
  have ht : T.det=b^(Fintype.card ν) := by
    unfold T
    simp only [Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_one,mul_one]
  have hp : T*H=Matrix.fromBlocks D (0:Matrix ν ν ℂ) L (b • (1:Matrix ν ν ℂ)) := by
    have hab : a*b=z^2-(k:ℂ)^2 := by unfold a b; ring
    unfold T H D
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.one_mul,Matrix.mul_one,
      Matrix.neg_mul,Matrix.mul_neg,smul_neg,Matrix.zero_mul,zero_add,add_neg_cancel,hab,sub_eq_add_neg,smul_zero]
  have hh : b^(Fintype.card ν)*H.det=D.det*b^(Fintype.card ν) := by
    have hz := congrArg Matrix.det hp
    rw [Matrix.det_mul,ht,Matrix.det_fromBlocks_zero₁₂,Matrix.det_smul,Matrix.det_one,mul_one] at hz
    exact hz
  exact mul_left_cancel₀ (pow_ne_zero _ hb) (hh.trans (mul_comm _ _))

theorem held_dirac_det_from_actual_squared_mass (L : Matrix ν ν ℂ) (k : ℝ) (z : ℂ) :
    (heldFiniteDirac L k-z • (1:Matrix (ν⊕ν) (ν⊕ν) ℂ)).det =
      ((z^2-(k:ℂ)^2) • (1:Matrix ν ν ℂ)-Lᴴ*L).det := by
  let f := fun z : ℂ => (heldFiniteDirac L k-z • (1:Matrix (ν⊕ν) (ν⊕ν) ℂ)).det
  let g := fun z : ℂ => ((z^2-(k:ℂ)^2) • (1:Matrix ν ν ℂ)-Lᴴ*L).det
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have he : f=g := Continuous.ext_on (dense_compl_singleton (-(k:ℂ))) hf hg (by
    intro w hw
    exact held_dirac_det_at_regular_shift L k w hw)
  exact congrFun he z

def heldScalarMu (L : Matrix ν ν ℂ) (i : ν) : ℝ :=
  (Matrix.posSemidef_conjTranspose_mul_self L).isHermitian.eigenvalues i

def heldPairedFrequency (L : Matrix ν ν ℂ) (k : ℝ) (i : ν) : ℝ :=
  Real.sqrt (k^2+heldScalarMu L i)

theorem held_dirac_exact_two_signed_frequencies (L : Matrix ν ν ℂ) (k : ℝ) (z : ℂ) :
    (heldFiniteDirac L k-z • (1:Matrix (ν⊕ν) (ν⊕ν) ℂ)).det =
      ∏ i, ((z-(heldPairedFrequency L k i:ℂ))*(z+(heldPairedFrequency L k i:ℂ))) := by
  rw [held_dirac_det_from_actual_squared_mass]
  let B := Lᴴ*L
  let U := (Matrix.posSemidef_conjTranspose_mul_self L).isHermitian.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (Matrix ν ν ℂ) (star U)
  have hB : C B=diagonal (fun i => (heldScalarMu L i:ℂ)) := by
    exact (Matrix.posSemidef_conjTranspose_mul_self L).isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  let ψ := z^2-(k:ℂ)^2
  have hc : C (ψ • (1:Matrix ν ν ℂ)-B)=
      diagonal (fun i => ψ-(heldScalarMu L i:ℂ)) := by
    rw [map_sub,map_smul,map_one,hB]
    ext i j
    by_cases e : i=j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,e]
  have hdet : (C (ψ • (1:Matrix ν ν ℂ)-B)).det=(ψ • (1:Matrix ν ν ℂ)-B).det := by
    let X := ψ • (1:Matrix ν ν ℂ)-B
    change (C X).det=X.det
    have he : C X=(star (U:Matrix ν ν ℂ))*X*U := by
      exact Unitary.conjStarAlgAut_star_apply (S:=ℂ) U X
    rw [he,Matrix.det_mul,Matrix.det_mul]
    calc
      _ = ((star (U:Matrix ν ν ℂ))*(U:Matrix ν ν ℂ)).det*X.det := by
        rw [Matrix.det_mul]
        ring
      _ = _ := by rw [Unitary.coe_star_mul_self,Matrix.det_one,one_mul]
  change (ψ • (1:Matrix ν ν ℂ)-B).det=_
  rw [←hdet,hc,Matrix.det_diagonal]
  apply Finset.prod_congr rfl
  intro i _
  have hμ : 0≤heldScalarMu L i := (Matrix.posSemidef_conjTranspose_mul_self L).eigenvalues_nonneg i
  have hs : (heldPairedFrequency L k i)^2=k^2+heldScalarMu L i := by
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) hμ)
  have hs' : (heldPairedFrequency L k i:ℂ)^2=(k:ℂ)^2+(heldScalarMu L i:ℂ) := by
    exact_mod_cast hs
  unfold ψ
  linear_combination hs'

theorem actual_held_mount_zero_paired_ground_energy (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) (ε k : ℝ) :
    let L := actualHeldMountMass S x a b Y ε
    ((heldFiniteDirac L k-(0:ℂ) • (1:Matrix (M⊕M) (M⊕M) ℂ)).det=
      ∏ i, ((0-(heldPairedFrequency L k i:ℂ))*(0+(heldPairedFrequency L k i:ℂ)))) ∧
    (∑ i, -heldPairedFrequency L k i)+(∑ i, heldPairedFrequency L k i)=0 := by
  intro L
  exact ⟨held_dirac_exact_two_signed_frequencies L k 0,by rw [Finset.sum_neg_distrib,neg_add_cancel]⟩

#print axioms held_dirac_det_from_actual_squared_mass
#print axioms held_dirac_exact_two_signed_frequencies
#print axioms actual_held_mount_zero_paired_ground_energy
end SAQG.Full.Dynamics
