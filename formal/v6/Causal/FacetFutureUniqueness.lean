import Causal.NativeFacetTransport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §8.3: the future normal match is forced by the marked native facets,
not an arbitrary additional boundary choice. This does not fix the exterior
open-turn reference normal. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix
noncomputable section

theorem lor_sub_right (x y z : V4) : lor x (y-z)=lor x y-lor x z := by
  simp [lor, Matrix.mulVec_sub,dotProduct_sub]

theorem lor_smul_right (x y : V4) (a : ℝ) : lor x (a • y)=a*lor x y := by
  simp [lor, Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem NativeFacet.only_zero_orthogonal_to_frame (A : NativeFacet) (v : V4)
    (h : ∀ i, lor (A.frame.col i) v=0) : v=0 := by
  have ortho : A.frameᵀ *ᵥ (eta4 *ᵥ v)=0 := by
    funext i
    change (fun k => A.frame k i) ⬝ᵥ (eta4 *ᵥ v)=0
    exact h i
  have hi : IsUnit (A.frameᵀ).det := by simpa only [Matrix.det_transpose] using A.frame_unit
  have zero : eta4 *ᵥ v=0 := by
    have e := congrArg (fun y : V4 => (A.frameᵀ)⁻¹ *ᵥ y) ortho
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ hi,one_mulVec,mulVec_zero] at e
    exact e
  funext i
  have e := congrFun zero i
  by_cases h0 : i=0 <;> simpa [eta4,Matrix.mulVec_diagonal,h0] using e

/-- The marked normal is not another arbitrary coordinate to identify:
given the actual spacelike facet marks, its future unit normal is unique
in each native Lorentz chart. -/
theorem NativeFacet.future_normal_unique (A : NativeFacet) (x : V4)
    (future : 0<x 0) (unit : lor x x=-1) (perp : ∀ i : Fin 3, lor x (A.edge i)=0) :
    x=A.normal := by
  let c := -(lor A.normal x)
  let d := x-c • A.normal
  have h : ∀ i, lor (A.frame.col i) d=0 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [NativeFacet.col_zero,d,lor_sub_right,lor_smul_right,A.unit,c]
      ring
    | succ i =>
      simp only [NativeFacet.col_succ,d,lor_sub_right,lor_smul_right]
      have hp : lor A.normal (A.edge i)=0 := A.perp i
      rw [lor_comm (A.edge i) x,lor_comm (A.edge i) A.normal,perp,hp]
      ring
  have repr : x=c • A.normal := sub_eq_zero.mp (A.only_zero_orthogonal_to_frame d h)
  have cp : 0<c := by
    have eq := congrFun repr 0
    change x 0=c*A.normal 0 at eq
    by_contra! hc
    have he := mul_nonpos_of_nonpos_of_nonneg hc A.future.le
    linarith
  have hc : c^2=1 := by
    have eq : lor (c • A.normal) (c • A.normal)= -1 := by rwa [← repr]
    rw [lor_smul_right,lor_comm (c • A.normal),lor_smul_right,A.unit] at eq
    nlinarith
  have cf : c=1 := by
    have he : (c-1)*(c+1)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by linarith))
  simpa only [cf,one_smul] using repr

/-- If a candidate sends the four marked vertices and sends the source
normal to a future unit normal perpendicular to the target facet, the
geometric gluing is forced by these data. -/
theorem transition_unique_with_future_orientation (A B : NativeFacet)
    (L : M4) (t : V4)
    (verts : ∀ i, t+L *ᵥ A.points i=B.points i)
    (future : 0<(L *ᵥ A.normal) 0)
    (unit : lor (L *ᵥ A.normal) (L *ᵥ A.normal)=-1)
    (perp : ∀ i : Fin 3, lor (L *ᵥ A.normal) (B.edge i)=0) :
    L=transition A B ∧ ∀ p, t+L *ᵥ p=transport A B p :=
  transition_unique A B L t verts (B.future_normal_unique _ future unit perp)

/-- No assumption that the candidate identifies the normal: it suffices
that it matches the four registered vertices, preserves the Lorentz form
and sends one actual future normal to the future branch. -/
theorem transition_unique_as_future_isometric_gluing (A B : NativeFacet)
    (L : M4) (t : V4)
    (verts : ∀ i, t+L *ᵥ A.points i=B.points i)
    (lorentz : Lᵀ*eta4*L=eta4) (future : 0<(L *ᵥ A.normal) 0) :
    L=transition A B ∧ ∀ p, t+L *ᵥ p=transport A B p := by
  have iso (x y : V4) : lor (L *ᵥ x) (L *ᵥ y)=lor x y := by
    rw [lor_mul,lorentz]
    rfl
  have edge (i : Fin 3) : L *ᵥ A.edge i=B.edge i := by
    unfold NativeFacet.edge
    rw [mulVec_sub,← verts i.succ,← verts 0]
    abel
  have un : lor (L *ᵥ A.normal) (L *ᵥ A.normal)=-1 := by rw [iso,A.unit]
  have perp (i : Fin 3) : lor (L *ᵥ A.normal) (B.edge i)=0 := by
    rw [← edge i,iso]
    exact A.perp i
  exact transition_unique_with_future_orientation A B L t verts future un perp

#print axioms NativeFacet.future_normal_unique
#print axioms transition_unique_as_future_isometric_gluing
end
end SAQG.Causal.FacetTransport

