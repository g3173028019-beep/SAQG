import Dynamics.DressedOctetReadout
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The original full-body ordered spin insertion uses the two actual
compressed propagators, as opposed to only comparing vacuum spectra.
The octet trace retains an explicit copy multiplicity. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1050000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_dressed_octet_pair_trace (S : SpectralPort ι) (x a b lam η : ℝ)
    (hlam : 0≤lam) (hη : 0≤η) :
    let D := tensorMass (diagonal S.mass) S.column x a b
    let V := actualDressedOctetPort S x a b
    let P := V*Vᵀ
    let A := (D^2+lam • (1:Matrix (ι×Copy) (ι×Copy) ℝ))⁻¹
    let B := (D^2+η • (1:Matrix (ι×Copy) (ι×Copy) ℝ))⁻¹
    Matrix.trace (P*A*P*B)=
      (Fintype.card Copy : ℝ)*
       (S.T lam/(1+signedNormSq x a b*S.T lam))*(S.T η/(1+signedNormSq x a b*S.T η)) := by
  intro D V P A B
  let g := fun z => S.T z/(1+signedNormSq x a b*S.T z)
  have hA : Vᵀ*A*V=g lam • (1:Matrix Copy Copy ℝ) :=
    actual_octet_dressed_port_resolvent S x a b lam hlam
  have hB : Vᵀ*B*V=g η • (1:Matrix Copy Copy ℝ) :=
    actual_octet_dressed_port_resolvent S x a b η hη
  change Matrix.trace (P*A*P*B)=(Fintype.card Copy:ℝ)*g lam*g η
  calc
    _ = Matrix.trace (V*((Vᵀ*A*V)*Vᵀ*B)) := by simp only [P,Matrix.mul_assoc]
    _ = Matrix.trace (((Vᵀ*A*V)*Vᵀ*B)*V) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Vᵀ*A*V)*(Vᵀ*B*V)) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hA,hB,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,
        Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
      ring

theorem actual_dressed_octet_one_rank_per_copy (S : SpectralPort ι) (x a b : ℝ) (j : Copy) :
    let v := (actualDressedOctetPort S x a b).col j
    (vecMulVec v v).rank=1 := by
  intro v
  let V := actualDressedOctetPort S x a b
  have hn : v ⬝ᵥ v=1 := by
    simpa [v,V,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,Matrix.col_apply] using
      congrArg (fun A : Matrix Copy Copy ℝ => A j j) (actual_octet_dressed_port_normalized S x a b)
  have hv : v≠0 := by
    intro h
    rw [h,zero_dotProduct] at hn
    exact zero_ne_one hn
  have hR : LinearMap.range (vecMulVec v v).mulVecLin=Submodule.span ℝ {v} := by
    apply le_antisymm
    · rintro w ⟨u,rfl⟩
      change vecMulVec v v *ᵥ u ∈ Submodule.span ℝ {v}
      rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro w hw
      have h : w=v := Set.mem_singleton_iff.mp hw
      subst w
      refine ⟨v,?_⟩
      change vecMulVec v v *ᵥ v=v
      rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul,hn,one_smul]
  rw [←Matrix.finrank_range_mulVecLin,hR,finrank_span_singleton hv]

#print axioms actual_dressed_octet_pair_trace
#print axioms actual_dressed_octet_one_rank_per_copy
end SAQG.Full.Dynamics

