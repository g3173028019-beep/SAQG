import Quantum.CopyCount
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Projection

open scoped BigOperators
open LinearMap Module Module.End
namespace SAQG.Quantum

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem end_apply_mul (A B : Module.End ℝ E) (x : E) :
    (A*B) x = A (B x) := rfl
private theorem sq_app (A : Module.End ℝ E) (h : A*A = 1) (x : E) :
    A (A x) = x := congrFun (congrArg DFunLike.coe h) x
private theorem anti_app (A B : Module.End ℝ E) (h : A*B = -(B*A)) (x : E) :
    A (B x) = -B (A x) := congrFun (congrArg DFunLike.coe h) x

private theorem involution_compl (A : Module.End ℝ E) (ha : A*A = 1) :
    IsCompl (A.eigenspace 1) (A.eigenspace (-1)) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x h1 h2
    rw [mem_eigenspace_iff, one_smul] at h1
    rw [mem_eigenspace_iff, neg_smul, one_smul] at h2
    have hx : x = -x := h1.symm.trans h2
    calc
      x = (2:ℝ)⁻¹ • (x+x) := by module
      _ = (2:ℝ)⁻¹ • (x+(-x)) := congrArg (fun y => (2:ℝ)⁻¹ • (x+y)) hx
      _ = 0 := by simp
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨(2:ℝ)⁻¹ • (x + A x), ?_, (2:ℝ)⁻¹ • (x - A x), ?_, ?_⟩
    · rw [mem_eigenspace_iff,map_smul,map_add,sq_app _ ha,one_smul,add_comm (A x) x]
    · rw [mem_eigenspace_iff,map_smul,map_sub,sq_app _ ha,neg_smul,one_smul]
      module
    · module

private theorem eigenspace_swap (A B : Module.End ℝ E) (hab : A*B = -(B*A)) (t : ℝ)
    (x : E) (hx : x ∈ A.eigenspace t) : B x ∈ A.eigenspace (-t) := by
  rw [mem_eigenspace_iff] at hx ⊢
  rw [anti_app A B hab, hx, map_smul, neg_smul]

private theorem product_stabilizes (A B C : Module.End ℝ E)
    (hab : A*B = -(B*A)) (hac : A*C = -(C*A)) (x : E) (hx : x ∈ A.eigenspace 1) :
    (B*C) x ∈ A.eigenspace 1 := by
  have h := eigenspace_swap A B hab (-1) _ (eigenspace_swap A C hac 1 x hx)
  simpa [end_apply_mul] using h

/-- Exact divisibility of a real common first-order copy space by eight.
No prior block normal form, quaternionic structure or spectral degeneracy
is assumed: all are obtained from the four operator anticommutators. -/
theorem eight_divides_clifford_copies [Module.Finite ℝ E]
    (A B C D : Module.End ℝ E)
    (ha : A*A = 1) (hb : B*B = 1) (hc : C*C = 1) (hd : D*D = 1)
    (hab : A*B = -(B*A)) (hac : A*C = -(C*A)) (had : A*D = -(D*A))
    (hbc : B*C = -(C*B)) (hbd : B*D = -(D*B)) (hcd : C*D = -(D*C)) :
    8 ∣ Module.finrank ℝ E := by
  let U := A.eigenspace (1:ℝ)
  let V := A.eigenspace (-1:ℝ)
  let f : U →ₗ[ℝ] V := B.restrict (eigenspace_swap A B hab 1)
  let g : V →ₗ[ℝ] U := B.restrict (fun x hx => by
    simpa [U] using eigenspace_swap A B hab (-1) x hx)
  let iso : U ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap f g (by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact sq_app B hb (x:E)) (by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact sq_app B hb (x:E))
  have hdim : Module.finrank ℝ U = Module.finrank ℝ V := iso.finrank_eq
  have hsum : Module.finrank ℝ U + Module.finrank ℝ V = Module.finrank ℝ E := by
    rw [← Module.finrank_prod]
    exact (U.prodEquivOfIsCompl V (involution_compl A ha)).finrank_eq
  let I : Module.End ℝ U := (B*C).restrict (product_stabilizes A B C hab hac)
  let J : Module.End ℝ U := (B*D).restrict (product_stabilizes A B D hab had)
  have hI0 : (B*C)*(B*C) = -1 := by
    calc
      (B*C)*(B*C) = B*(C*B)*C := by noncomm_ring
      _ = B*(-(B*C))*C := by rw [hbc,neg_neg]
      _ = -(B*B)*(C*C) := by noncomm_ring
      _ = -1 := by rw [hb,hc,mul_one]
  have hJ0 : (B*D)*(B*D) = -1 := by
    calc
      (B*D)*(B*D) = B*(D*B)*D := by noncomm_ring
      _ = B*(-(B*D))*D := by rw [hbd,neg_neg]
      _ = -(B*B)*(D*D) := by noncomm_ring
      _ = -1 := by rw [hb,hd,mul_one]
  have hIJ0 : (B*D)*(B*C) = -((B*C)*(B*D)) := by
    have h1 : (B*D)*(B*C) = -(D*C) := by
      calc
        (B*D)*(B*C) = B*(D*B)*C := by noncomm_ring
        _ = B*(-(B*D))*C := by rw [hbd,neg_neg]
        _ = -(B*B)*(D*C) := by noncomm_ring
        _ = -(D*C) := by simp [hb]
    have h2 : (B*C)*(B*D) = -(C*D) := by
      calc
        (B*C)*(B*D) = B*(C*B)*D := by noncomm_ring
        _ = B*(-(B*C))*D := by rw [hbc,neg_neg]
        _ = -(B*B)*(C*D) := by noncomm_ring
        _ = -(C*D) := by simp [hb]
    rw [h1,h2,hcd,neg_neg]
  have hI : I*I = -1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrFun (congrArg DFunLike.coe hI0) (x:E)
  have hJ : J*J = -1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrFun (congrArg DFunLike.coe hJ0) (x:E)
  have hIJ : J*I = -(I*J) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrFun (congrArg DFunLike.coe hIJ0) (x:E)
  obtain ⟨k,hk⟩ := quaternionic_half_dimension I J hI hJ hIJ
  exact ⟨k,by omega⟩

end SAQG.Quantum
