import Causal.RealizedGramBranch
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sections 8.3 and 12.1. A marked local cell has native coordinates,
not a common ambient development. The edge registration conditions are
literal signed-square-length equations on these native coordinates.
A shared face transition is computed by two real matrices, not stipulated
as a boost. The marked orientation may be negative for a particular face;
the two faces of each glued pair must agree in sign. -/
namespace SAQG.Causal
namespace FacetTransport
open Matrix
open scoped Matrix BigOperators
noncomputable section

abbrev V4 := Fin 4 → ℝ
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def eta4 : M4 := Matrix.diagonal (fun i => if i=0 then -(1:ℝ) else 1)
def lor (u v : V4) : ℝ := u ⬝ᵥ (eta4 *ᵥ v)
def basis4 (i : Fin 4) : V4 := Pi.single i 1

theorem eta4_det : eta4.det = -1 := by
  rw [eta4,det_diagonal,Fin.prod_univ_four]
  norm_num

theorem lor_mul (L : M4) (x y : V4) :
    lor (L *ᵥ x) (L *ᵥ y) = x ⬝ᵥ ((Lᵀ*eta4*L) *ᵥ y) := by
  unfold lor
  rw [dotProduct_comm (L *ᵥ x), ← Matrix.dotProduct_transpose_mulVec L x]
  simp only [← mulVec_mulVec, Matrix.mul_assoc]

theorem real_form_of_columns (L : M4) (i j : Fin 4) :
    (Lᵀ*eta4*L) i j = lor (L.col i) (L.col j) := by
  have H := lor_mul L (basis4 i) (basis4 j)
  simpa [basis4,Matrix.mulVec_single_one,single_dotProduct] using H.symm

theorem lor_sub_norm (x y : V4) :
    lor (x-y) (x-y) = lor x x+lor y y-2*lor x y := by
  simp [lor,eta4,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_four]
  ring

theorem lor_comm (x y : V4) : lor x y = lor y x := by
  simp [lor,eta4,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_four]
  ring

/-- Local coordinates of four registered vertices and the physical future
normal. Nonzero determinant makes the vertex marking and the noted normal
a genuinely oriented frame. The native charts need not agree numerically. -/
structure NativeFacet where
  points : Fin 4 → V4
  normal : V4
  future : 0<normal 0
  unit : lor normal normal = -1
  perp : ∀ i : Fin 3, lor normal (points i.succ-points 0)=0
  nondegenerate :
    ((Matrix.of fun k i : Fin 4 =>
      Fin.cases normal (fun j : Fin 3 => points j.succ-points 0) i k) : M4).det≠0

def NativeFacet.edge (A : NativeFacet) (i : Fin 3) : V4 := A.points i.succ-A.points 0
def NativeFacet.frame (A : NativeFacet) : M4 :=
  Matrix.of fun k i => Fin.cases A.normal A.edge i k
def NativeFacet.length (A : NativeFacet) (i j : Fin 4) : ℝ :=
  lor (A.points i-A.points j) (A.points i-A.points j)

theorem NativeFacet.frame_unit (A : NativeFacet) : IsUnit A.frame.det :=
  isUnit_iff_ne_zero.mpr A.nondegenerate

@[simp] theorem NativeFacet.col_zero (A : NativeFacet) : A.frame.col 0=A.normal := rfl
@[simp] theorem NativeFacet.col_succ (A : NativeFacet) (i : Fin 3) :
    A.frame.col i.succ=A.edge i := rfl

theorem NativeFacet.edge_dot_from_lengths (A : NativeFacet) (i j : Fin 3) :
    lor (A.edge i) (A.edge j) =
      (A.length i.succ 0+A.length j.succ 0-A.length i.succ j.succ)/2 := by
  have he : A.edge i-A.edge j=A.points i.succ-A.points j.succ := by
    funext k
    change (A.points i.succ k-A.points 0 k)-(A.points j.succ k-A.points 0 k)=A.points i.succ k-A.points j.succ k
    ring
  have H := lor_sub_norm (A.edge i) (A.edge j)
  rw [he] at H
  change A.length i.succ j.succ=A.length i.succ 0+A.length j.succ 0-2*lor (A.edge i) (A.edge j) at H
  linarith

/-- Equality of the actual six lengths, written in the two labelled
native coordinate systems, forces equality of their four-frame Grams. -/
theorem native_frame_grams_match (A B : NativeFacet)
    (h : ∀ i j, A.length i j=B.length i j) :
    A.frameᵀ*eta4*A.frame=B.frameᵀ*eta4*B.frame := by
  ext i j
  rw [real_form_of_columns,real_form_of_columns]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp only [NativeFacet.col_zero,A.unit,B.unit]
    | succ j => simp only [NativeFacet.col_zero,NativeFacet.col_succ,A.perp,B.perp,NativeFacet.edge]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simp only [NativeFacet.col_succ,NativeFacet.col_zero]
      rw [lor_comm (A.edge i),lor_comm (B.edge i)]
      exact (A.perp i).trans (B.perp i).symm
    | succ j =>
      simp only [NativeFacet.col_succ]
      rw [A.edge_dot_from_lengths,B.edge_dot_from_lengths,h,h,h]

def transition (A B : NativeFacet) : M4 := B.frame * A.frame⁻¹
def transport (A B : NativeFacet) (p : V4) : V4 :=
  B.points 0 + transition A B *ᵥ (p-A.points 0)

theorem transition_frame (A B : NativeFacet) : transition A B*A.frame = B.frame :=
  Matrix.nonsing_inv_mul_cancel_right A.frame B.frame A.frame_unit

theorem transition_column (A B : NativeFacet) (i : Fin 4) :
    transition A B *ᵥ A.frame.col i = B.frame.col i := by
  rw [← Matrix.mulVec_single_one A.frame i,mulVec_mulVec,transition_frame,Matrix.mulVec_single_one]

theorem transition_future_normal (A B : NativeFacet) :
    transition A B *ᵥ A.normal = B.normal :=
  transition_column A B 0

theorem transport_vertex (A B : NativeFacet) (i : Fin 4) :
    transport A B (A.points i)=B.points i := by
  cases i using Fin.cases with
  | zero => simp [transport]
  | succ i =>
    have H := transition_column A B i.succ
    change transition A B *ᵥ A.edge i=B.edge i at H
    change B.points 0+transition A B *ᵥ A.edge i=B.points i.succ
    rw [H,NativeFacet.edge]
    abel

theorem transition_preserves_form (A B : NativeFacet)
    (h : ∀ i j, A.length i j=B.length i j) :
    (transition A B)ᵀ*eta4*transition A B=eta4 := by
  let T := transition A B
  have hT : T*A.frame=B.frame := transition_frame A B
  have hi := Matrix.mul_nonsing_inv A.frame A.frame_unit
  have back : T*A.frame*A.frame⁻¹=T := Matrix.mul_nonsing_inv_cancel_right A.frame T A.frame_unit
  calc
    Tᵀ*eta4*T = (T*A.frame*A.frame⁻¹)ᵀ*eta4*(T*A.frame*A.frame⁻¹) := by rw [back]
    _ = (A.frame⁻¹)ᵀ*((T*A.frame)ᵀ*eta4*(T*A.frame))*A.frame⁻¹ := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = (A.frame⁻¹)ᵀ*(A.frameᵀ*eta4*A.frame)*A.frame⁻¹ := by
      rw [hT,← native_frame_grams_match A B h]
    _ = eta4 := by
      calc
        _ = (A.frame*A.frame⁻¹)ᵀ*eta4*(A.frame*A.frame⁻¹) := by
          simp only [Matrix.transpose_mul,Matrix.mul_assoc]
        _ = eta4 := by simp [hi]

theorem transition_isometry (A B : NativeFacet)
    (h : ∀ i j, A.length i j=B.length i j) (x y : V4) :
    lor (transition A B *ᵥ x) (transition A B *ᵥ y)=lor x y := by
  rw [lor_mul,transition_preserves_form A B h]
  rfl

set_option maxRecDepth 1200 in
theorem transition_orientation (A B : NativeFacet)
    (h : ∀ i j, A.length i j=B.length i j)
    (orientation : 0 < A.frame.det*B.frame.det) : (transition A B).det=1 := by
  have eq := congrArg Matrix.det (transition_frame A B)
  simp only [Matrix.det_mul] at eq
  have hp : 0<(transition A B).det := by
    by_contra! he
    have hn := mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg A.frame.det)
    have hprod : (transition A B).det*A.frame.det^2=A.frame.det*B.frame.det := by
      linear_combination A.frame.det*eq
    linarith
  have hn := congrArg Matrix.det (transition_preserves_form A B h)
  simp only [Matrix.det_mul,Matrix.det_transpose,eta4_det] at hn
  have hf : ((transition A B).det-1)*((transition A B).det+1)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by linarith))

theorem transition_reverse (A B : NativeFacet) :
    transition B A * transition A B = 1 := by
  unfold transition
  calc
    _ = (A.frame*B.frame⁻¹*B.frame)*A.frame⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul_cancel_right B.frame A.frame B.frame_unit,
      Matrix.mul_nonsing_inv _ A.frame_unit]

theorem transport_reverse (A B : NativeFacet) (x : V4) :
    transport B A (transport A B x)=x := by
  unfold transport
  rw [add_sub_cancel_left,mulVec_mulVec,transition_reverse,one_mulVec]
  abel

/-- The four vertices (including the marked origin) and the future normal
determine the actual affine gluing. This is uniqueness among all affine
maps with those agreements, not only assumed isometries. -/
theorem transition_unique (A B : NativeFacet) (L : M4) (t : V4)
    (verts : ∀ i, t+L *ᵥ A.points i=B.points i)
    (normal : L *ᵥ A.normal=B.normal) :
    L=transition A B ∧ ∀ p, t+L *ᵥ p=transport A B p := by
  have col (i : Fin 3) : L *ᵥ A.edge i=B.edge i := by
    unfold NativeFacet.edge
    rw [mulVec_sub,← verts i.succ,← verts 0]
    abel
  have mat : L*A.frame=B.frame := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, Matrix.mulVec_single_one,Matrix.mulVec_single_one]
    cases i using Fin.cases with
    | zero => exact normal
    | succ i => exact col i
  have lin : L=transition A B := by
    rw [transition,← mat,Matrix.mul_nonsing_inv_cancel_right _ _ A.frame_unit]
  refine ⟨lin,fun p => ?_⟩
  rw [transport,←lin,←verts 0,mulVec_sub]
  abel


def fromTuple (u : ℝ×ℝ×ℝ×ℝ) : V4 :=
  fun i => if i=0 then u.1 else if i=1 then u.2.1 else if i=2 then u.2.2.1 else u.2.2.2

theorem lor_from_tuple (x y : ℝ×ℝ×ℝ×ℝ) :
    lor (fromTuple x) (fromTuple y)=FixedFacet.lorentzDot4 x y := by
  simp [lor,eta4,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_four,fromTuple,FixedFacet.lorentzDot4]

theorem vectorized_displacement (x y : ℝ×ℝ×ℝ×ℝ) :
    fromTuple x-fromTuple y=fromTuple (FixedFacet.displacement x y) := by
  funext i
  fin_cases i <;> rfl

def canonicalPoint (G : FixedFacet.LorentzGram) (i : Fin 4) : V4 :=
  Fin.cases 0 (fun j : Fin 3 => fromTuple (G.markedSpoke true j.castSucc)) i

def canonicalNormal : V4 := basis4 0

def canonicalFrameExplicit (G : FixedFacet.LorentzGram) : M4 :=
  Matrix.of fun k i =>
    if i=0 then if k=0 then 1 else 0 else
    if i=1 then if k=1 then G.spatial.a else 0 else
    if i=2 then if k=1 then G.spatial.b else if k=2 then G.spatial.c else 0 else
    if k=1 then G.spatial.d else if k=2 then G.spatial.e else if k=3 then G.spatial.f else 0

def canonicalFacet (G : FixedFacet.LorentzGram) (H : G.Strict) : NativeFacet where
  points := canonicalPoint G
  normal := canonicalNormal
  future := by norm_num [canonicalNormal,basis4]
  unit := by norm_num [canonicalNormal,basis4,lor,eta4,Matrix.mulVec_diagonal,single_dotProduct]
  perp := by
    intro i
    simp only [canonicalPoint,Fin.cases_succ,Fin.cases_zero,sub_zero]
    fin_cases i <;>
      norm_num [canonicalNormal,basis4,lor,eta4,Matrix.mulVec_diagonal,single_dotProduct,
        fromTuple,FixedFacet.LorentzGram.markedSpoke,FixedFacet.LorentzGram.spoke0,
        FixedFacet.LorentzGram.spoke1,FixedFacet.LorentzGram.spoke2,FixedFacet.liftSpacelike]
  nondegenerate := by
    let F : M4 := Matrix.of fun k i => Fin.cases canonicalNormal
      (fun j : Fin 3 => canonicalPoint G j.succ-canonicalPoint G 0) i k
    change F.det≠0
    have equation : F=canonicalFrameExplicit G := by
      ext k i
      cases i using Fin.cases with
      | zero =>
        simp only [F,Matrix.of_apply,Fin.cases_zero]
        fin_cases k <;> norm_num [canonicalFrameExplicit,canonicalNormal,basis4]
        exact Pi.single_eq_same _ _
      | succ j =>
        simp only [F,Matrix.of_apply,Fin.cases_succ,canonicalPoint,Fin.cases_zero,sub_zero]
        fin_cases j <;> fin_cases k <;>
          norm_num [canonicalFrameExplicit,fromTuple,FixedFacet.LorentzGram.markedSpoke,
            FixedFacet.LorentzGram.spoke0,FixedFacet.LorentzGram.spoke1,FixedFacet.LorentzGram.spoke2,
            FixedFacet.liftSpacelike,FixedFacet.SpatialGram.spoke0,FixedFacet.SpatialGram.spoke1,
            FixedFacet.SpatialGram.spoke2]
    have ht : (canonicalFrameExplicit G).IsUpperTriangular := by
      intro i j hi
      fin_cases i <;> fin_cases j <;> norm_num at hi <;> norm_num [canonicalFrameExplicit]
    apply ne_of_gt
    rw [equation,Matrix.det_of_isUpperTriangular ht,Fin.prod_univ_four]
    simpa [canonicalFrameExplicit] using G.spatial.positive_spatial_orientation H.facet

theorem canonical_facet_realizes_exact_lengths (sq : Fin 5→Fin 5→ℝ)
    (metric : (FixedFacet.LorentzGram.fromSquaredEdges sq).Strict)
    (sym : ∀ i j, sq i j=sq j i) (diag : ∀ i, sq i i=0)
    (i j : Fin 4) :
    (canonicalFacet (FixedFacet.LorentzGram.fromSquaredEdges sq) metric).length i j =
      sq i.castSucc j.castSucc := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp [NativeFacet.length,canonicalFacet,canonicalPoint,lor,diag]
    | succ j =>
      let v := (FixedFacet.LorentzGram.fromSquaredEdges sq).markedSpoke true j.castSucc
      change lor (0-fromTuple v) (0-fromTuple v)=sq 0 j.castSucc.succ
      have H := lor_sub_norm 0 (fromTuple v)
      have h0 : lor (0:V4) 0=0 := by simp [lor]
      have hv : lor (0:V4) (fromTuple v)=0 := by simp [lor]
      rw [h0,hv,zero_add,mul_zero,sub_zero] at H
      rw [H,lor_from_tuple]
      exact FixedFacet.squared_edges_realize_spoke_lengths sq true sym diag metric j.castSucc
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [sym]
      let v := (FixedFacet.LorentzGram.fromSquaredEdges sq).markedSpoke true i.castSucc
      change lor (fromTuple v-0) (fromTuple v-0)=sq 0 i.castSucc.succ
      rw [sub_zero,lor_from_tuple]
      exact FixedFacet.squared_edges_realize_spoke_lengths sq true sym diag metric i.castSucc
    | succ j =>
      dsimp only [NativeFacet.length,canonicalFacet,canonicalPoint,Fin.cases_succ]
      rw [vectorized_displacement,lor_from_tuple]
      exact FixedFacet.squared_edges_realize_remaining_lengths sq true sym diag metric i.castSucc j.castSucc

/-- Two actual native presentations of locally realized cells, each with
its registered squared lengths corresponding to the matching marked face.
No equality between their ambient native coordinates is assumed. -/
structure RegisteredFacet (sq : Fin 5 → Fin 5 → ℝ) where
  facet : NativeFacet
  registered : ∀ i j, facet.length i j = sq i.castSucc j.castSucc

def canonicalRegisteredFacet (sq : Fin 5 → Fin 5 → ℝ)
    (strict : (FixedFacet.LorentzGram.fromSquaredEdges sq).Strict)
    (sym : ∀ i j, sq i j=sq j i) (diag : ∀ i, sq i i=0) : RegisteredFacet sq :=
  ⟨canonicalFacet (.fromSquaredEdges sq) strict,canonical_facet_realizes_exact_lengths sq strict sym diag⟩

theorem registered_transition_preserves_lorentz {sq sq' : Fin 5 → Fin 5 → ℝ}
    (A : RegisteredFacet sq) (B : RegisteredFacet sq')
    (shared : ∀ i j : Fin 4, sq i.castSucc j.castSucc=sq' i.castSucc j.castSucc)
    (orientation : 0 < A.facet.frame.det*B.facet.frame.det) :
    (transition A.facet B.facet)ᵀ*eta4*transition A.facet B.facet=eta4 ∧
      (transition A.facet B.facet).det=1 ∧
      (∀ i, transport A.facet B.facet (A.facet.points i)=B.facet.points i) ∧
      transition A.facet B.facet *ᵥ A.facet.normal=B.facet.normal := by
  have h i j := (A.registered i j).trans ((shared i j).trans (B.registered i j).symm)
  exact ⟨transition_preserves_form _ _ h,transition_orientation _ _ h orientation,transport_vertex _ _,
    transition_future_normal _ _⟩

#print axioms canonical_facet_realizes_exact_lengths
#print axioms registered_transition_preserves_lorentz
#print axioms transition_isometry
#print axioms transition_orientation
#print axioms transition_unique
end
end FacetTransport
end SAQG.Causal

