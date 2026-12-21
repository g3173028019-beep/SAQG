import Gravity.Section09HamiltonCompactObservations
import Gravity.Section09HamiltonPeriodicPack
import Gravity.MaterialNashAxialDiffeomorphism

/-! Actual inverse of the small axial deck map, packed in the same
real smooth section space. The construction reuses the existing
smooth small-perturbation inverse and the standard tame inversion rule. -/
noncomputable section
set_option autoImplicit false
open Function Set
open scoped Topology ContDiff NNReal
namespace SAQG.Sections.Gravity.Hamilton09

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]

private instance : CompactSpace unitCell :=
  isCompact_iff_compactSpace.mp (show IsCompact unitCell from isCompact_Icc)

def packedAxialSmallSet (S : RealTorusCinf (Fin 4) E) : Set E :=
  {u | ‖S.jetOnUnitCell 1 u‖ < 1}

theorem original_packed_axial_small_set_open (S : RealTorusCinf (Fin 4) E) :
    IsOpen (packedAxialSmallSet S) :=
  isOpen_lt ((continuous_norm (E:=C(unitCell,PeriodicDerivative (Fin 4) 1))).comp
    (S.continuous_jetOnUnitCell 1)) continuous_const

theorem original_packed_axial_inverse_exists (S : RealTorusCinf (Fin 4) E) {u : E}
    (hu : u∈packedAxialSmallSet S) :
    ∃ v : E, LeftInverse (actualDeckAdvance S v) (actualDeckAdvance S u) ∧
      RightInverse (actualDeckAdvance S v) (actualDeckAdvance S u) := by
  let c : ℝ≥0 := ‖S.jetOnUnitCell 1 u‖₊
  have c1 : c < 1 := by
    exact_mod_cast hu
  have bound (x : TorusCover) : ‖fderiv ℝ (S.read u) x‖₊ ≤ c := by
    have e : iteratedFDeriv ℝ 1 (S.read u) x =
        iteratedFDeriv ℝ 1 (S.read u) (fundamentalPoint x : TorusCover) :=
      (congrArg _ (original_fundamental_point_plus_lattice x).symm).trans
        (S.derivative_periodic u 1 _ _)
    have n : ‖iteratedFDeriv ℝ 1 (S.read u) x‖ ≤ ‖S.jetOnUnitCell 1 u‖ := by
      rw [e]
      exact ContinuousMap.norm_coe_le_norm (S.jetOnUnitCell 1 u) (fundamentalPoint x)
    rw [norm_iteratedFDeriv_one] at n
    exact_mod_cast n
  obtain ⟨f,read,smooth⟩ :=
    SAQG.Sections.Gravity.MaterialNash.original_small_axial_homeomorph_smooth_inverse
      (S.read u) (S.smooth u) c c1 bound
  have deck (x : TorusCover) (k : Fin 4→ℤ) : f (x+torusLattice k)=f x+torusLattice k := by
    rw [read, read]
    exact original_actual_deck_advance_equivariant S u x k
  have invDeck (x : TorusCover) (k : Fin 4→ℤ) :
      f.symm (x+torusLattice k)=f.symm x+torusLattice k := by
    apply f.injective
    rw [f.apply_symm_apply,deck,f.apply_symm_apply]
  let w : TorusCover→TorusCover := fun x=>f.symm x-x
  have sw : ContDiff ℝ ∞ w := smooth.sub contDiff_id
  have wp (x : TorusCover) (k : Fin 4→ℤ) : w (x+torusLattice k)=w x := by
    unfold w
    rw [invDeck]
    abel
  let v := S.pack w sw wp
  have V (x : TorusCover) : actualDeckAdvance S v x=f.symm x := by
    unfold actualDeckAdvance v
    rw [S.read_pack]
    change x+(f.symm x-x)=f.symm x
    abel
  exact ⟨v,fun x=> by rw [V,show actualDeckAdvance S u x=f x from (read x).symm,f.symm_apply_apply],
    fun x=> by rw [show actualDeckAdvance S u (actualDeckAdvance S v x)=
      f (actualDeckAdvance S v x) from (read _).symm,V,f.apply_symm_apply]⟩

def packedActualAxialInverse (S : RealTorusCinf (Fin 4) E) (u : E) : E := by
  classical
  exact if h : u∈packedAxialSmallSet S then Classical.choose (original_packed_axial_inverse_exists S h) else 0

theorem original_packed_axial_inverse_laws (S : RealTorusCinf (Fin 4) E) {u : E}
    (hu : u∈packedAxialSmallSet S) :
    LeftInverse (actualDeckAdvance S (packedActualAxialInverse S u)) (actualDeckAdvance S u) ∧
    RightInverse (actualDeckAdvance S (packedActualAxialInverse S u)) (actualDeckAdvance S u) := by
  simp only [packedActualAxialInverse,dite_eq_left hu]
  exact Classical.choose_spec (original_packed_axial_inverse_exists S hu)

theorem original_packed_axial_inverse_tame (S : RealTorusCinf (Fin 4) E)
    (standard : StandardDeckInversion S) :
    SmoothTameOn S.grade S.grade (packedAxialSmallSet S) (packedActualAxialInverse S) :=
  standard _ _ (original_packed_axial_small_set_open S)
    (fun _ hu => original_packed_axial_inverse_laws S hu)

#print axioms original_packed_axial_inverse_exists
#print axioms original_packed_axial_inverse_tame
end SAQG.Sections.Gravity.Hamilton09
