import Gravity.Section08ActualNormalConnectionConstruction
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Matrix

/-! Genuine local normalization from any symmetric nondegenerate
reference Lorentz matrix. The real matrix square map is inverted
*only near the identity*. Its same-branch uniqueness enforces
reference-metric self-adjointness, hence the exact congruence. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar
open scoped Topology ContDiff Matrix Matrix.Norms.Operator RightActions
noncomputable section
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 650

private abbrev M₄ := Matrix (Fin 4) (Fin 4) ℝ

def actualLocalLorentzAdjoint (B A : M₄) : M₄ := B⁻¹*Aᵀ*B

theorem actual_local_square_matrix_root_at_identity :
    ∃ e : OpenPartialHomeomorph M₄ M₄,
      (1:M₄)∈e.source ∧ (1:M₄)∈e.target ∧ (e : M₄→M₄)=(fun A=>A*A) ∧
      e.symm 1=1 ∧ ContDiffAt ℝ ∞ e.symm (1:M₄) := by
  let f := fun A : M₄=>A*A
  have F : ContDiff ℝ ∞ f := contDiff_id.mul contDiff_id
  let J : M₄≃L[ℝ] M₄ := ((LinearEquiv.smulOfNeZero ℝ M₄ 2 (by norm_num)).toContinuousLinearEquiv)
  have hJ (A : M₄) : J A=(2:ℝ) • A := rfl
  have D : HasFDerivAt f (J : M₄→L[ℝ] M₄) (1:M₄) := by
    let I : M₄→L[ℝ] M₄ := ContinuousLinearMap.id ℝ M₄
    have H : HasFDerivAt f ((1:M₄) • I+I <• (1:M₄)) (1:M₄) :=
      HasFDerivAt.mul' (𝕜:=ℝ) (hasFDerivAt_id (1:M₄)) (hasFDerivAt_id (1:M₄))
    have E : ((1:M₄) • I+I <• (1:M₄))=(J : M₄→L[ℝ] M₄) := by
      apply ContinuousLinearMap.ext
      intro A
      rw [show (J : M₄→L[ℝ] M₄) A=(2:ℝ) • A from hJ A]
      change (1:M₄)*A+A*(1:M₄)=(2:ℝ) • A
      rw [one_mul,mul_one,two_smul]
    exact E ▸ H
  have H : ContDiffAt ℝ ∞ f 1 := F.contDiffAt
  let e := H.toOpenPartialHomeomorph f D (by simp)
  have es : (1:M₄)∈e.source := H.mem_toOpenPartialHomeomorph_source D (by simp)
  have f1 : f 1=1 := one_mul 1
  have e1 : e 1=1 := f1
  have et : (1:M₄)∈e.target := e1 ▸ e.map_source es
  refine ⟨e,es,et,rfl,?_,?_⟩
  · exact (congrArg (fun A : M₄=>e.symm A) e1.symm).trans (e.left_inv es)
  · have inv := H.to_localInverse D (by simp)
    rwa [f1] at inv

theorem actual_smooth_near_identity_Lorentz_normalizing_frame (B : M₄) (sym : Bᵀ=B) (inv : IsUnit B.det) :
    ∃ N : M₄→M₄,ContDiffAt ℝ ∞ N B ∧ N B=1 ∧
      ∀ᶠ A in 𝓝 B, Aᵀ=A → (N A).det≠0 ∧ (N A)ᵀ*B*N A=A := by
  obtain ⟨e,es,et,ef,e1,smooth⟩ := actual_local_square_matrix_root_at_identity
  let P := fun A : M₄=>B⁻¹*A
  let N := fun A : M₄=>e.symm (P A)
  have PB : P B=1 := Matrix.nonsing_inv_mul B inv
  have CP : ContDiff ℝ ∞ P := contDiff_const.mul contDiff_id
  have CN : ContDiffAt ℝ ∞ N B := (show ContDiffAt ℝ ∞ e.symm (P B) by rw [PB]; exact smooth).comp B CP.contDiffAt
  have NB : N B=1 := by unfold N; rw [PB,e1]
  refine ⟨N,CN,NB,?_⟩
  let sharp := actualLocalLorentzAdjoint B
  have str : Continuous (fun A : M₄=>Aᵀ) := by
    exact continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  have CS : Continuous sharp := (continuous_const.mul str).mul continuous_const
  have S1 : sharp 1=1 := by
    unfold sharp actualLocalLorentzAdjoint
    rw [Matrix.transpose_one,mul_one,Matrix.nonsing_inv_mul _ inv]
  have X : ∀ᶠ A in 𝓝 B, P A∈e.target :=
    CP.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (PB.symm ▸ et))
  have S : ∀ᶠ A in 𝓝 B, sharp (N A)∈e.source :=
    (CS.continuousAt.comp CN.continuousAt).preimage_mem_nhds (e.open_source.mem_nhds (by change sharp (N B)∈e.source; rw [NB,S1]; exact es))
  have Cdet : ContinuousAt (fun A : M₄=>(N A).det) B :=
    (show Continuous (fun y : M₄=>y.det) from continuous_id.matrix_det).continuousAt.comp CN.continuousAt
  have det : ∀ᶠ A in 𝓝 B,(N A).det≠0 := by
    have Z : (N B).det≠0 := by rw [NB,Matrix.det_one]; norm_num
    exact Cdet.preimage_mem_nhds (isOpen_ne.mem_nhds Z)
  have trInv : (B⁻¹)ᵀ*B=1 := by
    have E := congrArg Matrix.transpose (Matrix.mul_nonsing_inv B inv)
    rwa [Matrix.transpose_mul,sym,Matrix.transpose_one] at E
  have adjProd (W : M₄) : sharp W*sharp W=sharp (W*W) := by
    unfold sharp actualLocalLorentzAdjoint
    rw [Matrix.transpose_mul]
    calc
      _=B⁻¹*Wᵀ*(B*B⁻¹)*Wᵀ*B := by simp only [Matrix.mul_assoc]
      _=_ := by simp only [Matrix.mul_nonsing_inv _ inv,mul_one,Matrix.mul_assoc]
  filter_upwards [X,S,det] with A hX hS hD hSym
  have ns : N A∈e.source := e.map_target hX
  have eN : N A*N A=P A := by
    have E := e.right_inv hX
    rw [ef] at E
    exact E
  have xS : sharp (P A)=P A := by
    unfold sharp actualLocalLorentzAdjoint P
    rw [Matrix.transpose_mul,hSym]
    calc
      _=B⁻¹*Aᵀ*((B⁻¹)ᵀ*B) := by simp only [Matrix.mul_assoc,hSym]
      _=_ := by rw [trInv,mul_one,hSym]
  have sN : sharp (N A)=N A := by
    apply e.injOn hS ns
    rw [ef]
    change sharp (N A)*sharp (N A)=N A*N A
    rw [adjProd,eN,xS]
  have AS : (N A)ᵀ*B=B*N A := by
    calc
      _=B*sharp (N A) := by
        unfold sharp actualLocalLorentzAdjoint
        rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ inv,one_mul]
      _=_ := by rw [sN]
  refine ⟨hD,?_⟩
  calc
    _=(B*N A)*N A := by rw [AS]
    _=B*(N A*N A) := Matrix.mul_assoc _ _ _
    _=A := by rw [eN]; unfold P; rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ inv,one_mul]

#print axioms actual_local_square_matrix_root_at_identity
#print axioms actual_smooth_near_identity_Lorentz_normalizing_frame
end
end SAQG.Sections.Gravity.ReggeInterpolation
