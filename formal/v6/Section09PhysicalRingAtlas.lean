import Section09PhysicalFiniteMaskAtlas
import Gravity.MaterialCKRegisteredCircle
import Gravity.MaterialActualRegisteredExteriorDifferential

/-! §9, 2827–2836. The physical full angular turn is the fourth
unit deck on the actual normalized torus. The finite masks are
subordinate to open *physical* chart domains of the same history.
Nothing outside the selected chart supports is deemed regular. -/
open Set Filter Function Finset Metric
open scoped ContDiff Topology BigOperators
namespace SAQG.Sections.Gravity.Smooth9
namespace RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialExterior

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option linter.unusedSectionVars false

def angularLattice : Lattice := Pi.single 3 1

def physicalAngularDeck (q : Spacetime) : Spacetime :=
  (q.1,q.2.1,q.2.2.1,q.2.2.2 + 2*Real.pi)

theorem actual_angular_deck_normalizes (q : Spacetime) :
    spacetimeChart (physicalAngularDeck q) = spacetimeChart q + latticeVector angularLattice := by
  funext i
  fin_cases i <;>
    simp [spacetimeChart,physicalAngularDeck,latticeVector,angularLattice]
  change (q.2.2.2 + 2*Real.pi)/(2*Real.pi) = q.2.2.2/(2*Real.pi)+1
  rw [add_div,div_self (by positivity [Real.pi_pos])]

def registeredPhysicalSite (p : LiftedTube) : Spacetime :=
  (p.1 0,p.1 1,p.1 2,p.2)

theorem registered_physical_site_deck (p : LiftedTube) :
    registeredPhysicalSite (materialAngularDeck p) = physicalAngularDeck (registeredPhysicalSite p) :=
  rfl

def normalizedPhysicalSite (p : LiftedTube) : Coord := spacetimeChart (registeredPhysicalSite p)

theorem normalized_physical_site_deck (p : LiftedTube) :
    normalizedPhysicalSite (materialAngularDeck p) =
      normalizedPhysicalSite p + latticeVector angularLattice :=
  actual_angular_deck_normalizes (registeredPhysicalSite p)

theorem registered_physical_site_continuous : Continuous registeredPhysicalSite := by
  unfold registeredPhysicalSite
  fun_prop

theorem normalized_physical_site_continuous : Continuous normalizedPhysicalSite :=
  spacetimeChart.continuous.comp registered_physical_site_continuous

def physicalRing : Set LiftedTube := ({0} : Set Lateral) ×ˢ initialAngularPeriod

def normalizedRing : Set Coord := normalizedPhysicalSite '' physicalRing

theorem normalized_ring_compact : IsCompact normalizedRing :=
  (isCompact_singleton.prod isCompact_Icc).image normalized_physical_site_continuous

variable {ι : Type*}

def physicalChartDomains (O : ι→Set Spacetime) (i : ι) : Set Coord :=
  spacetimeChart.symm ⁻¹' O i

/-- Positive physical tube radius is selected after finite masks have
been fixed, by compactness of the *whole* angular period. -/
theorem original_physical_ring_finite_periodic_atlas (O : ι→Set Spacetime)
    (openChart : ∀ i, IsOpen (O i))
    (ringCover : ∀ y∈initialAngularPeriod, ∃ i, registeredPhysicalSite (0,y)∈O i) :
    ∃ A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing,
    ∃ δ>0, ∀ p∈ball (0 : Lateral) δ ×ˢ initialAngularPeriod,
      exteriorWeight (physicalChartDomains O) A (normalizedPhysicalSite p)=0 ∧
      (∑ C ∈ A.charts, atlasWeight (physicalChartDomains O) A C (normalizedPhysicalSite p))=1 := by
  let D := physicalChartDomains O
  have opens (i : ι) : IsOpen (D i) := (openChart i).preimage spacetimeChart.symm.continuous
  have cover : normalizedRing ⊆ ⋃ i, D i := by
    rintro _ ⟨⟨l,y⟩,hr,rfl⟩
    obtain ⟨i,hi⟩ := ringCover y hr.2
    have h0 : l=0 := hr.1
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change spacetimeChart.symm (spacetimeChart (registeredPhysicalSite (l,y))) ∈ O i
    simpa only [ContinuousLinearEquiv.symm_apply_apply,h0] using hi
  obtain ⟨A⟩ := finite_native_mask_atlas D normalized_ring_compact opens cover
  let U : Set Coord := ⋃ C ∈ A.charts, C.inner D
  have uo : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  let V : Set LiftedTube := normalizedPhysicalSite ⁻¹' U
  have vo : IsOpen V := uo.preimage normalized_physical_site_continuous
  have sel : physicalRing ⊆ V := fun p hp => A.covers ⟨p,hp,rfl⟩
  obtain ⟨W,Y,wo,_,w0,hY,hWY⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc vo sel
  have winterior : (0 : Lateral) ∈ W := w0 (by simp)
  obtain ⟨δ,δpos,subset⟩ := Metric.mem_nhds_iff.mp (wo.mem_nhds winterior)
  exact ⟨A,δ,δpos,fun p hp =>
    atlas_no_exterior_on_inner_cover D A _ (hWY ⟨subset hp.1,hY hp.2⟩)⟩

/-- When the mask is active, its lifted point is read from the *actual*
physical chart and its local state can be taken from the single
analytic immersion. No state at an inactive point enters this rule. -/
theorem physical_mask_reads_regular_actual_state (O : ι→Set Spacetime)
    {X : Spacetime → MovingInput} (Q : ι → MovingInput → Prop)
    (actual : ∀ i q, q ∈ O i → Q i (X q))
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (x : Coord)
    (act : atlasWeight (physicalChartDomains O) A C x≠0) :
    ∃! k : Lattice, x-latticeVector k ∈ closedBall C.center C.bump.rOut ∧
      spacetimeChart.symm (x-latticeVector k) ∈ O C.nativeIndex ∧
      Q C.nativeIndex (X (spacetimeChart.symm (x-latticeVector k))) := by
  obtain ⟨k,⟨hk,hreg⟩,unique⟩ :=
    active_mask_reads_own_native_chart (physicalChartDomains O) A C x act
  exact ⟨k,⟨hk,hreg,actual _ _ hreg⟩,fun j hj => unique j ⟨hj.1,hj.2.1⟩⟩

theorem native_mask_actual_cofactor_collar (O : ι→Set Spacetime)
    (X : Spacetime → MovingInput) (par : ChartParameters)
    (N : ι → MovingInput → Fin 9 → Tangent)
    (actual : ∀ i q, q ∈ O i →
      OriginalNativeAxialCollarData par originalMaterialSpacetimeDirections (N i) (X q))
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (x : Coord)
    (act : atlasWeight (physicalChartDomains O) A C x≠0) :
    ∃! k : Lattice, x-latticeVector k ∈ closedBall C.center C.bump.rOut ∧
      spacetimeChart.symm (x-latticeVector k) ∈ O C.nativeIndex ∧
      OriginalNativeAxialCollarData par originalMaterialSpacetimeDirections (N C.nativeIndex)
        (X (spacetimeChart.symm (x-latticeVector k))) :=
  physical_mask_reads_regular_actual_state O (fun i =>
    OriginalNativeAxialCollarData par originalMaterialSpacetimeDirections (N i)) actual A C x act

#print axioms actual_angular_deck_normalizes
#print axioms normalized_physical_site_deck
#print axioms original_physical_ring_finite_periodic_atlas
#print axioms native_mask_actual_cofactor_collar

end
end RingMask
end SAQG.Sections.Gravity.Smooth9
