import Gravity.Section09HamiltonActualAmbientWindow
import Gravity.Section09HamiltonPackedAmbientC4

/-! Join the true ambient C4 observation with the centered collar and
construct the actual all-state donor family used by the finite lift. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 1800
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

variable {I J E AC : Type*} [Fintype J]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup AC] [Module ℝ AC] [UniformSpace AC]
  {O : I→Set Spacetime}

/-- Exact constructed donors and padded overlap sites, from the same
compact analytic reference and the ordinary linear axial route. No
compact-open observation, inverse displacement estimate or local
donor coefficient hypothesis remains as an input. -/
theorem original_construct_actual_common_ambient_donor_family
    (S : RealTorusCinf PackedSectionSlot E) (Ax : RealTorusCinf (Fin 4) AC)
    (route : StandardLinearTorusRoute S Ax)
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (Cj : J→NativeMaskChart (physicalChartDomains O)) (center : ∀ i,(Cj i).center∈normalizedRing)
    (p : ChartParameters) (C : PhysicalDonorKernelCharts p)
    (X₀ : MovingInput→MovingInput) (R : J→MovingInput→CorrectionBackgroundProfile)
    (V K : J→Set MovingInput) (oV : ∀ i,IsOpen (V i))
    (kC : ∀ i,IsCompact (K i)) (kIn : ∀ i,K i⊆V i)
    (U₀ : Set E) (o₀ : IsOpen U₀) (h₀ : (0:E)∈U₀)
    (sx₀ : ∀ i,ContDiffOn ℝ ∞ X₀ (V i)) (sr : ∀ i,ContDiffOn ℝ ∞ (R i) (V i))
    (phys : ∀ i q,q∈V i→∀ j,skewTraceless ((R i q j).2))
    (refJet : ∀ i,MapsTo (originalAmbientPackedSite S p X₀ R 0 i).physicalFourthJet (K i)
      (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (seed : ∀ i,MapsTo hNormalizedSite (closedBall (Cj i).center (Cj i).bump.rOut) (interior (K i))) :
    ∃ (U : Set E) (ε : ℝ) (b : J→ContDiffBump (0:FieldOffsets)) (D : E→J→ValidPackedDonor),
      IsOpen U ∧ (0:E)∈U ∧ U⊆U₀ ∧ 0<ε ∧
      (∀ i,(Cj i).center∈normalizedRing ∧ (Cj i).bump.rOut+2*ε<1/2) ∧
      (∀ a∈U,commonPackedAxialState S Ax a∈packedAxialSmallSet Ax ∧
        ‖Ax.jetOnUnitCell 0 (commonPackedAxialState S Ax a)‖≤ε) ∧
      ∀ a∈U,∀ i,
        (D a i).L=originalAmbientPackedSite S p X₀ R a i ∧
        (D a i).L.p=p ∧ (D a i).L.d=originalMaterialSpacetimeDirections ∧
        (D a i).L.X=actualPackedImmersion S X₀ a ∧ (D a i).L.R=R i ∧
        (D a i).region=interior (K i) ∧
        (D a i).Ψ=commonPackedAxialAdvance S Ax a ∧ (D a i).Φ=commonPackedAxialInverse S Ax a ∧
        (D a i).dual=originalMaterialSpacetimeDual ∧
        (D a i).θ=originalNativeTargetWeight (physicalChartDomains O) A (Cj i) ∧
        (D a i).wgt=chartTransverseDonorWeight A (Cj i) (b i) ∧
        (D a i).center=(Cj i).center ∧ (D a i).radius=(Cj i).bump.rOut ∧ (D a i).slack=ε ∧
        (originalAmbientPackedSite S p X₀ R a i).Valid (interior (K i)) ∧
        MapsTo (D a i).L.physicalFourthJet (D a i).region (ringWholeProfileGuard p C.profile C.decoder C.mark) ∧
        ∀ q∈closedBall (Cj i).center ((Cj i).bump.rOut+ε),
          hNormalizedSite q∈interior (K i) ∧
          hNormalizedSite (packedNativeAxialCover (S.read a) q)∈interior (K i) ∧
          hNormalizedSite (commonPackedAxialInverse S Ax a q)∈interior (K i) := by
  let L := originalAmbientPackedSite S p X₀ R
  have sx (a : E) (i : J) : ContDiffOn ℝ ∞ (L a i).X (V i) :=
    original_packed_ambient_immersion_smoothOn S X₀ (sx₀ i) a
  have cjet (i : J) : Continuous (fun a=>(L a i).physicalFourthJetOn
      (kIn i) (oV i) (sx a i) (sr i)) :=
    original_actual_packed_ambient_fourth_jet_observation S p X₀ (R i)
      (kC i) (kIn i) (oV i) (sx₀ i) (sr i)
  obtain ⟨U,_,ε,b,oU,inU,sub,ε0,_,ctr,ax,now⟩ :=
    original_common_current_ambient_donor_window S Ax route A Cj center p C X₀ R V K oV kC kIn
      U₀ o₀ h₀ sx sr phys cjet refJet seed
  obtain ⟨D,hD⟩ :=
    original_actual_moving_window_donors S Ax A Cj b p C L (fun i=>interior (K i)) U 0 inU
      (fun _ _ _=>rfl) (fun _ _ _=>rfl) (fun a ha i=>(now a ha i).1)
      (fun a ha i=>(now a ha i).2.2.1) (fun a ha i=>(now a ha i).2.2.2.1)
      (fun a ha=>(ax a ha).1) (fun _=>ε) (fun _=>ε0.le) (fun a ha _=>(ax a ha).2)
      (fun i=>by linarith [(ctr i).2])
  refine ⟨U,ε,b,D,oU,inU,sub,ε0,ctr,ax,?_⟩
  intro a ha i
  obtain ⟨ls,lp,ld,lv,pf,pb,de,theta,weight,center,radius,slack,guard⟩ := hD a ha i
  have lx : (D a i).L.X=actualPackedImmersion S X₀ a := by
    rw [ls]
    rfl
  have lr : (D a i).L.R=R i := by rw [ls]; rfl
  exact ⟨ls,lp,ld,lx,lr,lv,pf,pb,de,theta,weight,center,radius,slack,
    (now a ha i).1,guard,(now a ha i).2.2.2.2⟩

#print axioms original_construct_actual_common_ambient_donor_family
end SAQG.Sections.Gravity.Hamilton09
