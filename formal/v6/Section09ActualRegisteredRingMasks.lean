import Section09PhysicalMaskedFieldGlue

/-! Read the *same* actual registered history on every selected native
mask support, and carry its physical angular return to the normalized
atlas. The lift is never evaluated as a regular chart at an inactive
point. -/
open Set Metric
open scoped ContDiff BigOperators Topology
namespace SAQG.Sections.Gravity.Smooth9
namespace RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialExterior

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

def readLiftedPhysicalSite (q : Spacetime) : LiftedTube :=
  (WithLp.toLp 2 ![q.1,q.2.1,q.2.2.1],q.2.2.2)

@[simp] theorem physical_site_readLifted (q : Spacetime) :
    registeredPhysicalSite (readLiftedPhysicalSite q) = q := by
  rcases q with ⟨t,x,z,y⟩
  rfl

@[simp] theorem readLifted_physical_site (p : LiftedTube) :
    readLiftedPhysicalSite (registeredPhysicalSite p) = p := by
  rcases p with ⟨l,y⟩
  apply Prod.ext
  · change WithLp.toLp 2 ![l 0,l 1,l 2] = l
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  · rfl

def normalizedActualHistoryPoint (f : LiftedTube → FieldOffsets) (x : Coord) : MovingInput :=
  actualHistoryInput f (readLiftedPhysicalSite (spacetimeChart.symm x))

theorem original_normalized_actual_history_readback (f : LiftedTube → FieldOffsets) (p : LiftedTube) :
    normalizedActualHistoryPoint f (normalizedPhysicalSite p)=actualHistoryInput f p := by
  simp [normalizedActualHistoryPoint,normalizedPhysicalSite]

/-- Existing registered angular covariance is preserved, not replaced
by false periodicity of the raw compact coordinates. -/
theorem original_normalized_actual_history_deck (f : LiftedTube→FieldOffsets) (p : LiftedTube)
    (twist : f (materialAngularDeck p)=originalRegisteredOffsetTwist (f p)) :
    normalizedActualHistoryPoint f (normalizedPhysicalSite p + latticeVector angularLattice) =
      registeredDeck (normalizedActualHistoryPoint f (normalizedPhysicalSite p)) := by
  rw [← normalized_physical_site_deck,original_normalized_actual_history_readback,
    original_normalized_actual_history_readback]
  exact original_actual_history_input_has_deck twist

variable {ι : Type*}

theorem original_actual_registered_mask_cofactor (O : ι→Set Spacetime)
    (f : LiftedTube → FieldOffsets) (par : ChartParameters)
    (N : ι → MovingInput → Fin 9 → Tangent)
    (actual : ∀ i p, registeredPhysicalSite p ∈ O i →
      OriginalNativeAxialCollarData par originalMaterialSpacetimeDirections (N i) (actualHistoryInput f p))
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (x : Coord)
    (act : atlasWeight (physicalChartDomains O) A C x≠0) :
    ∃! k : Lattice, x-latticeVector k ∈ closedBall C.center C.bump.rOut ∧
      spacetimeChart.symm (x-latticeVector k) ∈ O C.nativeIndex ∧
      OriginalNativeAxialCollarData par originalMaterialSpacetimeDirections (N C.nativeIndex)
        (normalizedActualHistoryPoint f (x-latticeVector k)) := by
  apply native_mask_actual_cofactor_collar O (fun q => actualHistoryInput f (readLiftedPhysicalSite q))
    par N _ A C x act
  intro i q h
  exact actual i _ (by simpa using h)

#print axioms original_normalized_actual_history_readback
#print axioms original_normalized_actual_history_deck
#print axioms original_actual_registered_mask_cofactor

end
end RingMask
end SAQG.Sections.Gravity.Smooth9
