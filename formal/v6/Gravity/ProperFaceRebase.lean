import Gravity.SimplexRebase
import Gravity.SpacelikeTriangleFlux
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Gauge-free physical parameter invariance: if two affine charts name
the same actual vertices up to a barycentric permutation, they induce
the same proper Lorentz Gram area/volume against every continuous test. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section

private def flatInnerRight (u : Coord) : Coord →ₗ[ℝ] ℝ where
  toFun v := lorentz u v
  map_add' v w := by
    unfold lorentz d4
    simp only [Pi.add_apply]
    ring
  map_smul' a v := by
    unfold lorentz d4
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

private def flatInner : LinearMap.BilinForm ℝ Coord where
  toFun u := flatInnerRight u
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change lorentz (u+v) w=lorentz u w+lorentz v w
    unfold lorentz d4
    simp only [Pi.add_apply]
    ring
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    change lorentz (a • u) w=a*lorentz u w
    unfold lorentz d4
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

structure ProperParam (n : ℕ) where
  base : Coord
  tangent : Ref n →L[ℝ] Coord

def ProperParam.embed {n : ℕ} (P : ProperParam n) (x : Ref n) : Coord :=
  P.base+P.tangent x

def ProperParam.vertex {n : ℕ} (P : ProperParam n) (i : Option (Fin n)) : Coord :=
  P.embed (simplexRefVertex i)

def ProperParam.form {n : ℕ} (P : ProperParam n) : LinearMap.BilinForm ℝ (Ref n) :=
  flatInner.comp P.tangent.toLinearMap P.tangent.toLinearMap

def ProperParam.gram {n : ℕ} (P : ProperParam n) : Matrix (Fin n) (Fin n) ℝ :=
  P.form.toMatrix'

theorem ProperParam.gram_apply {n : ℕ} (P : ProperParam n) (i j : Fin n) :
    P.gram i j=lorentz (P.tangent (refAxis i)) (P.tangent (refAxis j)) := by
  have he (i : Fin n) : Pi.single i (1:ℝ)=refAxis i := by
    funext j
    simp [refAxis,Pi.single_apply,eq_comm]
  rw [ProperParam.gram,LinearMap.BilinForm.toMatrix'_apply,he i,he j]
  rfl

def ProperParam.density {n : ℕ} (P : ProperParam n) : ℝ :=
  Real.sqrt P.gram.det

def ProperParam.testedArea {n : ℕ} (P : ProperParam n) (φ : Coord → ℝ) : ℝ :=
  P.density*(∫ x in solid n, φ (P.embed x))

def ProperParam.rebaseParam {n : ℕ} (P : ProperParam n) (σ : Equiv.Perm (Option (Fin n))) : ProperParam n :=
  ⟨P.embed (rebase σ 0),P.tangent.comp (rebaseLinear σ)⟩

theorem ProperParam.embed_rebased {n : ℕ} (P : ProperParam n) (σ : Equiv.Perm (Option (Fin n))) (x : Ref n) :
    (P.rebaseParam σ).embed x=P.embed (rebase σ x) := by
  simp [ProperParam.embed,ProperParam.rebaseParam,rebase,map_add,add_assoc]

theorem ProperParam.rebase_gram {n : ℕ} (P : ProperParam n) (σ : Equiv.Perm (Option (Fin n))) :
    (P.rebaseParam σ).gram=(LinearMap.toMatrix' (rebaseLinear σ).toLinearMap).transpose*P.gram*(rebaseLinear σ).toLinearMap.toMatrix' := by
  have h : (P.rebaseParam σ).form=P.form.comp (rebaseLinear σ).toLinearMap (rebaseLinear σ).toLinearMap := rfl
  unfold ProperParam.gram
  rw [h,LinearMap.BilinForm.toMatrix'_comp]

theorem ProperParam.rebase_density {n : ℕ} (P : ProperParam n) (σ : Equiv.Perm (Option (Fin n))) :
    (P.rebaseParam σ).density=P.density := by
  have h : ((rebaseLinear σ).det)^2=1 :=
    by simpa using ((sq_eq_sq_iff_abs_eq_abs (rebaseLinear σ).det (1:ℝ)).2
      (by rw [rebase_jacobian_one,abs_one]))
  unfold ProperParam.density
  rw [P.rebase_gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix']
  congr 1
  change (rebaseLinear σ).det*P.gram.det*(rebaseLinear σ).det=P.gram.det
  calc
    _ = P.gram.det*((rebaseLinear σ).det)^2 := by ring
    _ = _ := by rw [h,mul_one]

theorem ProperParam.rebase_testedArea {n : ℕ} (P : ProperParam n) (σ : Equiv.Perm (Option (Fin n)))
    (φ : Coord → ℝ) : (P.rebaseParam σ).testedArea φ=P.testedArea φ := by
  unfold ProperParam.testedArea
  rw [P.rebase_density]
  simp_rw [P.embed_rebased]
  exact congrArg (fun z : ℝ => P.density*z) (rebase_integral_invariant σ (φ ∘ P.embed))

theorem ProperParam.embed_barycentric {n : ℕ} (P : ProperParam n) (x : Ref n) :
    P.embed x=∑ i : Option (Fin n), baryWeight x i • P.vertex i := by
  rw [Fintype.sum_option]
  change P.base+P.tangent x =
    height x • P.embed 0 + ∑ i : Fin n, x i • P.embed (refAxis i)
  unfold ProperParam.embed
  simp only [map_zero,add_zero,smul_add,Finset.sum_add_distrib,←Finset.sum_smul,←map_smul]
  rw [←map_sum,refAxis_sum,←add_assoc,←add_smul]
  have h : height x+(∑ i : Fin n,x i)=1 := by unfold height; ring
  rw [h,one_smul]

theorem ProperParam.equal_of_embed_eq {n : ℕ} {P Q : ProperParam n}
    (he : P.embed=Q.embed) : P=Q := by
  have hb : P.base=Q.base := by
    have h0 := congrFun he 0
    simpa [ProperParam.embed] using h0
  have ht : P.tangent=Q.tangent := by
    have hp : HasFDerivAt P.embed P.tangent (0:Ref n) := P.tangent.hasFDerivAt.const_add _
    have hq : HasFDerivAt Q.embed Q.tangent (0:Ref n) := Q.tangent.hasFDerivAt.const_add _
    rw [←he] at hq
    exact hp.unique hq
  cases P; cases Q
  simp_all

theorem ProperParam.same_vertices_rebased {n : ℕ} (P Q : ProperParam n)
    (σ : Equiv.Perm (Option (Fin n))) (matchesVertex : ∀ i, Q.vertex i=P.vertex (σ i)) :
    Q.rebaseParam σ=P := by
  apply ProperParam.equal_of_embed_eq
  funext x
  rw [Q.embed_rebased,Q.embed_barycentric,P.embed_barycentric]
  simp_rw [rebase_baryWeight,matchesVertex]
  exact Equiv.sum_comp σ (fun i => baryWeight x i • P.vertex i)

theorem ProperParam.same_vertices_proper_test {n : ℕ} (P Q : ProperParam n)
    (σ : Equiv.Perm (Option (Fin n))) (matchesVertex : ∀ i, Q.vertex i=P.vertex (σ i))
    (φ : Coord → ℝ) : Q.testedArea φ=P.testedArea φ :=
  (Q.rebase_testedArea σ φ).symm.trans (congrArg (fun R : ProperParam n => R.testedArea φ)
    (P.same_vertices_rebased Q σ matchesVertex))

end
end SAQG.Sections.Gravity.ReggeInterpolation
