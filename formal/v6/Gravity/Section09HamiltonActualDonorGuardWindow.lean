import Gravity.Section09HamiltonPreparedReferenceGuard
import Gravity.Section09HamiltonActualWindowDonors
import Gravity.Section09HamiltonPackedMaterialGuard

/-! Choose one common protected state-only compact tube for every
actual native donor, using its fixed-base reference and the literal
material projection of the actual prepared state. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 2700
open Set Metric
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

variable {Ix E F A J M Z MS : Type*} [Fintype Ix]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z]
  [AddCommGroup MS] [Module ℝ MS] [UniformSpace MS]

attribute [local irreducible] PhysicalDonorKernelCharts.order PhysicalDonorKernelCharts.jointDomain

/-- From the actual private reference chart in the same physical
parameter p, derive the exact prepared material guard used below. -/
private theorem preparedRefInFixedChart {p : ChartParameters}
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z)
    (B : FixedDonorChartReference) (D : ValidPackedDonor) (C : PhysicalDonorKernelCharts p)
    (sameP : D.L.p=p) (axes : D.L.d=originalMaterialSpacetimeDirections)
    (guard : MapsTo D.L.physicalFourthJet D.region (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (ref : E) (X₀ : MovingInput→MovingInput) (weight : PhysicalTargetWeight)
    {V : Set TorusCover} (oV : IsOpen V) (site : V⊆B.sites)
    (validSite : MapsTo hNormalizedSite V D.region)
    (sameX : EqOn D.L.X (actualPackedImmersion S X₀ ref) D.region)
    (base : EqOn B.base (X₀ ∘ hNormalizedSite) V)
    (sameR : EqOn (D.L.R ∘ hNormalizedSite) B.normals V) :
    ∀ x∈V, (actualCorrectionDirectionalJet coverAxis C.order
      (fun y j=>S.read ref y (.inl (.inl j))) x,x)∈B.packedKernelDomain C := by
  subst p
  intro x hx
  have H := original_actual_prepared_reference_enters_native_coefficient_guard
    S T A₀ J₀ M₀ Z₀ B D C axes guard ref X₀ weight oV site validSite sameX base sameR 0 x hx
  have R := original_prepared_periodic_tuple_material_jet_exact S T A₀ J₀ M₀ Z₀
    (ref,0) weight C.order x
  dsimp only at H R
  rw [R] at H
  exact H

theorem ValidPackedDonor.original_active_within_original_donor_ball
    (D : ValidPackedDonor) (x : TorusCover) (active : D.activeSite x) :
    x∈closedBall D.center (D.radius+D.slack) := by
  by_contra h
  exact (original_localized_packed_donor_displacement_support D.θ D.wgt D.projection D.Ψ D.Φ
    D.left D.right D.center D.radius D.slack D.slackNonneg D.support D.moved x h).1 active

private theorem commonNativeGuardAtSymbolicOrder
    (S : RealTorusCinf PackedSectionSlot E)
    (MS₀ : RealTorusCinf HamiltonCoord MS) (route : StandardLinearTorusRoute S MS₀)
    (D : E→Ix→ValidPackedDonor)
    (n : ℕ) (dom : Ix→Set (CorrectionJet (HamiltonCoord→ℝ) n×TorusCover))
    (oDom : ∀ i,IsOpen (dom i))
    (ref : E) (U₀ : Set E) (o₀ : IsOpen U₀) (h₀ : ref∈U₀)
    (center : Ix→TorusCover) (radius outer : Ix→ℝ) (margin : ∀ i,radius i<outer i)
    (centerD : ∀ x∈U₀,∀ i,(D x i).center=center i)
    (radiusD : ∀ x∈U₀,∀ i,(D x i).radius+(D x i).slack≤radius i)
    (H : ∀ i,∀ q∈closedBall (center i) (radius i),
      (actualCorrectionDirectionalJet coverAxis n (fun y j=>S.read ref y (.inl (.inl j))) q,q)∈dom i) :
    ∃ (U : Set E) (K : Ix→Set (CorrectionJet (HamiltonCoord→ℝ) n×TorusCover)),
      IsOpen U ∧ ref∈U ∧ U⊆U₀ ∧
      (∀ i,IsCompact (K i) ∧ K i⊆dom i ∩ Prod.snd ⁻¹' ball (center i) (outer i)) ∧
      ∀ a∈U,∀ i x,(D a i).activeSite x →
        x∈closedBall (center i) (radius i) ∧
        (actualCorrectionDirectionalJet coverAxis n
          (fun y j=>S.read a y (.inl (.inl j))) x,x)∈K i := by
  obtain ⟨U,K,oU,hu,sub,hK,state⟩ :=
    original_common_guard_of_actual_packed_material S MS₀ route n
      (fun _=>ContinuousLinearMap.id ℝ (CorrectionJet (HamiltonCoord→ℝ) n))
      center radius outer margin dom oDom ref U₀ o₀ h₀ H
  refine ⟨U,K,oU,hu,sub,hK,?_⟩
  intro a ha i x active
  have L := (D a i).original_active_within_original_donor_ball x active
  rw [centerD a (sub ha) i] at L
  have Q := closedBall_subset_closedBall (radiusD a (sub ha) i) L
  exact ⟨Q,state a ha i x Q⟩

theorem original_common_actual_donor_guard_window {p : ChartParameters}
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (Z₀ : RealTorusCinf PreparedPackedRow Z)
    (MS₀ : RealTorusCinf HamiltonCoord MS) (route : StandardLinearTorusRoute S MS₀)
    (B : Ix→FixedDonorChartReference) (D : E→Ix→ValidPackedDonor) (C : PhysicalDonorKernelCharts p)
    (ref : E) (X₀ : MovingInput→MovingInput) (weight : Ix→PhysicalTargetWeight)
    (U₀ : Set E) (o₀ : IsOpen U₀) (h₀ : ref∈U₀)
    (V : Ix→Set TorusCover) (oV : ∀ i,IsOpen (V i)) (site : ∀ i,V i⊆(B i).sites)
    (center : Ix→TorusCover) (radius outer : Ix→ℝ) (margin : ∀ i,radius i<outer i)
    (ballIn : ∀ i,closedBall (center i) (radius i)⊆V i)
    (centerD : ∀ x∈U₀,∀ i,(D x i).center=center i)
    (radiusD : ∀ x∈U₀,∀ i,(D x i).radius+(D x i).slack≤radius i)
    (sameP : ∀ i,(D ref i).L.p=p)
    (axes : ∀ i,(D ref i).L.d=originalMaterialSpacetimeDirections)
    (guard : ∀ i,MapsTo (D ref i).L.physicalFourthJet (D ref i).region
      (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (validSite : ∀ i,MapsTo hNormalizedSite (V i) (D ref i).region)
    (sameX : ∀ i, EqOn (D ref i).L.X (actualPackedImmersion S X₀ ref) (D ref i).region)
    (base : ∀ i,EqOn (B i).base (X₀ ∘ hNormalizedSite) (V i))
    (sameR : ∀ i,EqOn ((D ref i).L.R ∘ hNormalizedSite) (B i).normals (V i)) :
    ∃ (U : Set E) (K : Ix→Set (CorrectionJet (HamiltonCoord→ℝ) C.order×TorusCover)),
      IsOpen U ∧ ref∈U ∧ U⊆U₀ ∧
      (∀ i,IsCompact (K i) ∧ K i⊆(B i).packedKernelDomain C ∩ Prod.snd ⁻¹' ball (center i) (outer i)) ∧
      ∀ a∈U,∀ i x,(D a i).activeSite x →
        x∈closedBall (center i) (radius i) ∧
        (actualCorrectionDirectionalJet coverAxis C.order
          (fun y j=>S.read a y (.inl (.inl j))) x,x)∈K i := by
  have H (i : Ix) (x : TorusCover) (hx : x∈closedBall (center i) (radius i)) :
      (actualCorrectionDirectionalJet coverAxis C.order
        (fun y j=>S.read ref y (.inl (.inl j))) x,x)∈(B i).packedKernelDomain C :=
    preparedRefInFixedChart S T A₀ J₀ M₀ Z₀ (B i) (D ref i) C (sameP i)
      (axes i) (guard i) ref X₀ (weight i) (oV i) (site i) (validSite i)
      (sameX i) (base i) (sameR i) x (ballIn i hx)
  exact commonNativeGuardAtSymbolicOrder S MS₀ route D C.order
    (fun i=>(B i).packedKernelDomain C) (fun i=>(B i).packedKernelDomain_open C)
    ref U₀ o₀ h₀ center radius outer margin centerD radiusD H

#print axioms ValidPackedDonor.original_active_within_original_donor_ball
#print axioms original_common_actual_donor_guard_window
end SAQG.Sections.Gravity.Hamilton09
