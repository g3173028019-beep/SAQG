import Gravity.Section09HamiltonDirectPackedTable
import Gravity.MaterialMovingSeamSplit
open SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
noncomputable section
namespace SAQG.Sections.Gravity.Hamilton09
def angularPhysicalTranslation : MovingInput := ((0,0,0,2*Real.pi),0)
def angularCoverTranslation : TorusCover := Pi.single (3:Fin 4) 1
theorem angular_cover_translation_exact :
    packedNativeChart angularPhysicalTranslation=angularCoverTranslation := by
  funext i
  fin_cases i <;> simp [packedNativeChart,angularPhysicalTranslation,angularCoverTranslation,spacetimeChart]
theorem normalized_site_angular_translation (x : TorusCover) :
    hNormalizedSite (x+angularCoverTranslation)=hNormalizedSite x+angularPhysicalTranslation := by
  apply Prod.ext
  · change spacetimeChart.symm (x+angularCoverTranslation)=spacetimeChart.symm x+angularPhysicalTranslation.1
    rw [map_add,←angular_cover_translation_exact]
    change spacetimeChart.symm x + spacetimeChart.symm (spacetimeChart angularPhysicalTranslation.1) = _
    rw [spacetimeChart.symm_apply_apply]
  · simp [hNormalizedSite,angularPhysicalTranslation]
theorem angular_only_deck_of_two_lateral_representatives
    (x : TorusCover) (k l : Lattice)
    (kactive : ∀ i : Fin 4,i≠3→ |(x-latticeVector k) i| < (1:ℝ)/2)
    (lactive : ∀ i : Fin 4,i≠3→ |(x-latticeVector l) i| < (1:ℝ)/2) :
    x-latticeVector l=(x-latticeVector k)+(k 3-l 3) • angularCoverTranslation := by
  funext i
  by_cases J : i=3
  · subst i
    simp [angularCoverTranslation,latticeVector,Int.cast_sub]
  · have A := abs_lt.mp (kactive i J)
    have B := abs_lt.mp (lactive i J)
    simp only [Pi.sub_apply,latticeVector] at A B
    have lo : (-1:ℝ) < (k i:ℝ)-(l i:ℝ) := by linarith [A.2,B.1]
    have hi : (k i:ℝ)-(l i:ℝ)<1 := by linarith [A.1,B.2]
    have Ilo : (-1:ℤ)<k i-l i := by exact_mod_cast lo
    have Ihi : k i-l i<(1:ℤ) := by exact_mod_cast hi
    have Q : k i=l i := by omega
    simp [angularCoverTranslation,latticeVector,J,Q]
#print axioms angular_cover_translation_exact
#print axioms normalized_site_angular_translation
#print axioms angular_only_deck_of_two_lateral_representatives

def overlapDeckRate (w : MovingInput) : MovingInput := (w.1,registeredDeckOffsets w.2)
theorem overlap_deck_add (q w : MovingInput) :
    registeredDeck (q+w)=registeredDeck q+overlapDeckRate w := by
  apply Prod.ext
  · rcases q with ⟨⟨a,b,c,d⟩,u⟩
    rcases w with ⟨⟨e,f,g,h⟩,v⟩
    simp [registeredDeck,overlapDeckRate,ct,cx,cz,cy,Prod.add_def,add_right_comm]
  · funext i
    fin_cases i <;> simp [registeredDeck,overlapDeckRate,registeredDeckOffsets,Pi.add_apply,add_comm]

theorem packed_immersion_literal_angular_deck
    (X₀ : MovingInput→MovingInput) (f : PackedForwardField)
    (F : Function.Periodic f angularCoverTranslation) {q : MovingInput}
    (Xresp : X₀ (q+angularPhysicalTranslation)=registeredDeck (X₀ q)) :
    packedNativeImmersion X₀ f (q+angularPhysicalTranslation)=
      registeredDeck (packedNativeImmersion X₀ f q) := by
  let x := packedNativeChart q
  have D : packedNativeChart (q+angularPhysicalTranslation)=x+angularCoverTranslation := by
    rw [map_add,angular_cover_translation_exact]
  let u := unpackMaterialTangent x (packedForwardMaterialRead (f x))
  have B : unpackMaterialTangent (x+angularCoverTranslation) (packedForwardMaterialRead (f x)) =
      overlapDeckRate u := by
    have P := original_packed_material_angular_return x u
    change packedMaterialTangent (x+angularCoverTranslation) (overlapDeckRate u)=packedMaterialTangent x u at P
    rw [show packedMaterialTangent x u=packedForwardMaterialRead (f x) from
      original_pack_unpacked_material_tangent x _] at P
    rw [←P,original_unpack_packed_material_tangent]
  show X₀ (q+angularPhysicalTranslation)+nativeUnpackField
    (packedNativeChart (q+angularPhysicalTranslation), f (packedNativeChart (q+angularPhysicalTranslation))) =
    registeredDeck (X₀ q+u)
  rw [Xresp,D,F x,overlap_deck_add]
  exact congrArg (fun w=>registeredDeck (X₀ q)+w) B

theorem packed_axial_angular_deck (f : PackedForwardField)
    (F : Function.Periodic f angularCoverTranslation) (q : MovingInput) :
    hActualAxialMap (packedNativeAxialCover f) (q+angularPhysicalTranslation) =
      hActualAxialMap (packedNativeAxialCover f) q+angularPhysicalTranslation := by
  let x := packedNativeChart q
  have D : packedNativeChart (q+angularPhysicalTranslation)=x+angularCoverTranslation := by
    rw [map_add,angular_cover_translation_exact]
  apply Prod.ext
  · change spacetimeChart.symm (packedNativeAxialCover f (packedNativeChart (q+angularPhysicalTranslation))) =
      spacetimeChart.symm (packedNativeAxialCover f x)+angularPhysicalTranslation.1
    rw [D,show packedNativeAxialCover f (x+angularCoverTranslation)=
      packedNativeAxialCover f x+angularCoverTranslation by unfold packedNativeAxialCover; rw [F x]; abel,
      map_add,←angular_cover_translation_exact]
    change spacetimeChart.symm (packedNativeAxialCover f x) +
      spacetimeChart.symm (spacetimeChart angularPhysicalTranslation.1) = _
    rw [spacetimeChart.symm_apply_apply]
  · simp [hActualAxialMap,actualAxialSpacetimeExtension,angularPhysicalTranslation]

#print axioms packed_immersion_literal_angular_deck
#print axioms packed_axial_angular_deck

end SAQG.Sections.Gravity.Hamilton09
