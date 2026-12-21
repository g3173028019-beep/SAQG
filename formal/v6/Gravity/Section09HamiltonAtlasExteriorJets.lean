import Gravity.Section09HamiltonDirectForwardAtlas
import Gravity.Section09HamiltonDirectPackedRead
import Gravity.Section09HamiltonExteriorPacking

/-! The two actual first jets of the periodic state keep all material
and axial slots fixed along the exterior correction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

def erasePackedExteriorJet (a : PackedForwardJet) : PackedForwardJet
  | (d,.inl i)=>a (d,.inl i)
  | (_,.inr _)=>0

def eraseAtlasExterior (z : ForwardJetPair×TorusCover) : ForwardJetPair×TorusCover :=
  ((erasePackedExteriorJet z.1.1,erasePackedExteriorJet z.1.2),z.2)

def atlasExteriorIndependent (F : ForwardAtlasKernel) : Prop :=
  ∀ z,F (eraseAtlasExterior z)=F z

theorem original_atlas_exterior_erasure_idempotent (z : ForwardJetPair×TorusCover) :
    eraseAtlasExterior (eraseAtlasExterior z)=eraseAtlasExterior z := by
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> rcases i with ⟨d,a|a⟩ <;> rfl
  · rfl

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

private theorem packed_firstJet_interior_of_same
    (f g : PackedForwardField) (q : TorusCover)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (H : ∀ s i,f s (.inl i)=g s (.inl i)) :
    erasePackedExteriorJet (actualFirstJet f q)=erasePackedExteriorJet (actualFirstJet g q) := by
  funext r
  rcases r with ⟨d,i|i⟩
  · cases d with
    | none => exact H q i
    | some s =>
      let L : (PackedSectionSlot→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj (.inl i)
      have Eq : L ∘ f=L ∘ g := funext fun q=>H q i
      have Fx := (L.hasFDerivAt.comp q hf.hasFDerivAt).fderiv
      have Gx := (L.hasFDerivAt.comp q hg.hasFDerivAt).fderiv
      have D := Fx.symm.trans ((congrArg (fun h=>fderiv ℝ h q) Eq).trans Gx)
      exact congrArg (fun d : TorusCover→L[ℝ]ℝ=>d (coverAxis s)) D
  · rfl

theorem original_exterior_axis_preserves_actual_moved_cover
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (x : E) (k : F) (t : ℝ) (q : TorusCover) :
    packedNativeAxialCover (S.read (x+t • originalPackedExteriorCorrection S T k)) q =
      packedNativeAxialCover (S.read x) q := by
  have V := original_packed_exterior_path_interior S T x k t
  unfold packedNativeAxialCover
  congr 1
  funext i
  exact congrFun (congrFun V q) (.inr i)

theorem original_actual_atlas_exterior_axis_jet_pair
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (x : E) (k : F) (t : ℝ) (q z : TorusCover) :
    let xt:=x+t • originalPackedExteriorCorrection S T k
    eraseAtlasExterior ((actualFirstJet (S.read xt) q,
      actualFirstJet (S.read xt) (packedNativeAxialCover (S.read xt) q)),z) =
    eraseAtlasExterior ((actualFirstJet (S.read x) q,
      actualFirstJet (S.read x) (packedNativeAxialCover (S.read x) q)),z) := by
  intro xt
  have V := original_packed_exterior_path_interior S T x k t
  have Iv (p : TorusCover) (i : HamiltonCoord⊕Fin 4) :
      S.read xt p (.inl i)=S.read x p (.inl i) :=
    congrFun (congrFun V p) i
  have J (p : TorusCover) := packed_firstJet_interior_of_same (S.read xt) (S.read x) p
    ((S.smooth xt).differentiable (by simp) p) ((S.smooth x).differentiable (by simp) p) Iv
  have mv : packedNativeAxialCover (S.read xt) q=packedNativeAxialCover (S.read x) q :=
    original_exterior_axis_preserves_actual_moved_cover S T x k t q
  rw [mv]
  exact Prod.ext (Prod.ext (J q) (J _)) rfl

#print axioms original_atlas_exterior_erasure_idempotent
#print axioms original_exterior_axis_preserves_actual_moved_cover
#print axioms original_actual_atlas_exterior_axis_jet_pair
end SAQG.Sections.Gravity.Hamilton09
