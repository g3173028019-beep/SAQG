import Gravity.Section09HamiltonSplitTame
import Gravity.Section09HamiltonPeriodicPack

/-! The original exterior correction is a genuine periodic section
of the same packed carrier. It simply copies the ten independent
metric and one mark channels, leaving both interior blocks zero.
The cited order-zero linear routing rule applies to that actual map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09

section Pack
variable {I E F : Type*} [Fintype I]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def exteriorRowsOnly : (HamiltonPhysicalRow→ℝ)→ₗ[ℝ](I⊕HamiltonPhysicalRow→ℝ) where
  toFun a := Sum.elim (fun _=>0) a
  map_add' a b := by
    funext r
    cases r <;> simp
  map_smul' a b := by
    funext r
    cases r <;> simp

omit [Fintype I] in
@[simp] theorem exteriorRowsOnly_inl (a : HamiltonPhysicalRow→ℝ) (i : I) :
    exteriorRowsOnly a (.inl i)=0 := rfl

omit [Fintype I] in
@[simp] theorem exteriorRowsOnly_inr (a : HamiltonPhysicalRow→ℝ) (r : HamiltonPhysicalRow) :
    (exteriorRowsOnly (I:=I)) a (.inr r)=a r := rfl

def originalPackedInteriorRows (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E)
    (x : E) : TorusCover→I→ℝ := fun q i=>S.read x q (.inl i)

def originalPackedExteriorRows (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E)
    (x : E) : TorusCover→HamiltonPhysicalRow→ℝ := fun q r=>S.read x q (.inr r)

private theorem exterior_input_smooth (T : PhysicalTarget F) (k : F) :
    ContDiff ℝ ∞ (fun q=>(exteriorRowsOnly (I:=I)) (T.read k q)) := by
  apply contDiff_pi.mpr
  intro r
  cases r with
  | inl i => exact contDiff_const
  | inr i => exact contDiff_pi.mp (T.smooth k) i

private def exteriorSectionRows (T : PhysicalTarget F) :
    F→ₗ[ℝ](TorusCover→I⊕HamiltonPhysicalRow→ℝ) :=
  LinearMap.pi fun q=>exteriorRowsOnly.comp ((LinearMap.proj q).comp T.read)

private theorem exteriorSectionRows_smooth (T : PhysicalTarget F) (k : F) :
    ContDiff ℝ ∞ ((exteriorSectionRows (I:=I) T) k) :=
  exterior_input_smooth T k

omit [Fintype I] in
private theorem exteriorSectionRows_periodic (T : PhysicalTarget F) (k : F)
    (q : TorusCover) (l : Fin 4→ℤ) :
    exteriorSectionRows (I:=I) T k (q+torusLattice l)=exteriorSectionRows T k q :=
  congrArg exteriorRowsOnly (T.periodic k q l)

def originalPackedExteriorCorrection
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (T : PhysicalTarget F) :
    F→ₗ[ℝ]E :=
  S.packLinear (exteriorSectionRows T) (exteriorSectionRows_smooth T)
    (exteriorSectionRows_periodic T)

theorem original_packed_exterior_read
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (T : PhysicalTarget F) (k : F)
    (q : TorusCover) :
    S.read (originalPackedExteriorCorrection S T k) q=exteriorRowsOnly (T.read k q) :=
  congrFun (S.read_packLinear (exteriorSectionRows T) (exteriorSectionRows_smooth T)
    (exteriorSectionRows_periodic T) k) q

theorem original_packed_exterior_path_interior
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (T : PhysicalTarget F) (x : E) (k : F) (t : ℝ) :
    originalPackedInteriorRows S (x+t • originalPackedExteriorCorrection S T k)=
      originalPackedInteriorRows S x := by
  funext q i
  simp only [originalPackedInteriorRows,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    original_packed_exterior_read,exteriorRowsOnly_inl,smul_zero,add_zero]

theorem original_packed_exterior_path_outside
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (T : PhysicalTarget F) (x : E) (k : F) (t : ℝ)
    (q : TorusCover) (r : HamiltonPhysicalRow) :
    originalPackedExteriorRows S (x+t • originalPackedExteriorCorrection S T k) q r=
      originalPackedExteriorRows S x q r+t*T.read k q r := by
  simp only [originalPackedExteriorRows,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    original_packed_exterior_read,exteriorRowsOnly_inr,smul_eq_mul]

theorem original_packed_exterior_correction_is_jointly_tame
    (S : RealTorusCinf (I⊕HamiltonPhysicalRow) E) (T : PhysicalTarget F)
    (U : Set E) (oU : IsOpen U) (route : StandardLinearTorusPairRoute S T S) :
    SmoothTameOn (productGrade S.grade T.grade) S.grade (U×ˢuniv)
      (fun z : E×F=>originalPackedExteriorCorrection S T z.2) := by
  let L : (((I⊕HamiltonPhysicalRow)→ℝ)×(HamiltonPhysicalRow→ℝ))→ₗ[ℝ]
      ((I⊕HamiltonPhysicalRow)→ℝ) :=
    exteriorRowsOnly.comp (LinearMap.snd ℝ ((I⊕HamiltonPhysicalRow)→ℝ) (HamiltonPhysicalRow→ℝ))
  exact route (U×ˢuniv) (fun z : E×F=>originalPackedExteriorCorrection S T z.2)
    L (oU.prod isOpen_univ) (fun z _ q=>original_packed_exterior_read S T z.2 q)

end Pack

#print axioms original_packed_exterior_read
#print axioms original_packed_exterior_path_interior
#print axioms original_packed_exterior_path_outside
#print axioms original_packed_exterior_correction_is_jointly_tame
end SAQG.Sections.Gravity.Hamilton09
