import Gravity.Section09HamiltonActualAmbientDonorFamily
import Gravity.Section09HamiltonActualFixedChartReference
import Gravity.Section09HamiltonAngularOverlapCarrier

/-! Projection data for the already checked constructed-window lift.
Every chart is an active element of the same original centered atlas.
There is one ambient reference and one fixed carried normal field. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1900
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialExterior
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

variable {I E AC : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup AC] [Module ℝ AC] [UniformSpace AC]
  {O : I→Set Spacetime}

structure ActualAmbientAtlasProjectionData
    (S : RealTorusCinf PackedSectionSlot E) (Ax : RealTorusCinf (Fin 4) AC)
    (N : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (p : ChartParameters) (C : PhysicalDonorKernelCharts p) (X₀ : MovingInput→MovingInput)
    (R₀ : MovingInput→CorrectionBackgroundProfile) (Ω K : Set MovingInput) (U₀ : Set E) where
  U : Set E
  openU : IsOpen U
  zeroU : (0:E)∈U
  sub : U⊆U₀
  D : E→N.charts→ValidPackedDonor
  B : N.charts→FixedDonorChartReference
  nativeV : N.charts→Set TorusCover
  vOpen : ∀ i,IsOpen (nativeV i)
  basisIn : ∀ i,nativeV i⊆(B i).sites
  core : N.charts→ℝ
  outer : N.charts→ℝ
  margin : ∀ i,core i<outer i
  small : ∀ i,outer i<1/2
  coreIn : ∀ i,closedBall i.1.center (core i)⊆nativeV i
  donorWidth : ∀ a∈U,∀ i,(D a i).radius+(D a i).slack≤core i
  guard : ∀ a∈U,∀ i,MapsTo (D a i).L.physicalFourthJet (D a i).region
    (ringWholeProfileGuard p C.profile C.decoder C.mark)
  seedSites : ∀ i,MapsTo hNormalizedSite (nativeV i) (D 0 i).region
  base : ∀ i,EqOn (B i).base (X₀ ∘ hNormalizedSite) (nativeV i)
  normals : ∀ a∈U,∀ i,∀ y∈nativeV i,hNormalizedSite y∈(D a i).region→
    (D a i).L.R (hNormalizedSite y)=(B i).normals y
  sameP : ∀ a∈U,∀ i,(D a i).L.p=p
  sameD : ∀ a∈U,∀ i,(D a i).L.d=originalMaterialSpacetimeDirections
  dual : ∀ a∈U,∀ i,(D a i).dual=originalMaterialSpacetimeDual
  sameX : ∀ a∈U,∀ i,(D a i).L.X=actualPackedImmersion S X₀ a
  sameΨ : ∀ a∈U,∀ i,(D a i).Ψ=commonPackedAxialAdvance S Ax a
  sameΦ : ∀ a∈U,∀ i,(D a i).Φ=commonPackedAxialInverse S Ax a
  smallAxial : ∀ a∈U,commonPackedAxialState S Ax a∈packedAxialSmallSet Ax
  sameCenter : ∀ a∈U,∀ (i : N.charts),(D a i).center=i.1.center
  weight : ∀ a∈U,∀ (i : N.charts) x,
    (D a i).wgt (hNormalizedSite x)=originalNativeTargetWeight (physicalChartDomains O) N i.1 x
  padCenter : ∀ a∈U,∀ i,(D a i).center∈normalizedRing
  padRadius : ∀ a∈U,∀ i,0<(D a i).radius+(D a i).slack
  valid : ∀ a∈U,∀ (_i : N.charts),(currentPackedForwardSite p X₀ (S.read a) R₀).Valid (interior K)
  sites : ∀ a∈U,∀ (i : N.charts),∀ x∈closedBall i.1.center i.1.bump.rOut,
    hNormalizedSite x∈interior K ∧ hNormalizedSite (packedNativeAxialCover (S.read a) x)∈interior K
  padSites : ∀ a∈U,∀ (i : N.charts) b,b∈U→
    ∀ x∈closedBall (D a i).center ((D a i).radius+(D a i).slack),
      hNormalizedSite x∈interior K ∧ hNormalizedSite (packedNativeAxialCover (S.read b) x)∈interior K
  deckGerm : ∀ q∈interior K,
    ∀ᶠ z in 𝓝 q,X₀ (z+angularPhysicalTranslation)=registeredDeck (X₀ z)
  forwardRef : ∀ (i : N.charts),∀ x∈closedBall i.1.center i.1.bump.rOut,
    hNormalizedSite x∈Ω ∧ hNormalizedSite (packedNativeAxialCover (S.read (0:E)) x)∈Ω ∧
    packedNativeImmersion X₀ (S.read 0) (hNormalizedSite (packedNativeAxialCover (S.read 0) x))∈C.profile ∧
    actualMovingMarkJet (packedNativeImmersion X₀ (S.read 0))
      (originalMaterialSpacetimeDirections 3) (hNormalizedSite x)∈C.mark

private theorem original_native_slice_transverse_weight
    (N : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (i : N.charts) (b : ContDiffBump (0:FieldOffsets)) (x : TorusCover) :
    chartTransverseDonorWeight N i.1 b (hNormalizedSite x)=
      originalNativeTargetWeight (physicalChartDomains O) N i.1 x := by
  have h : b (0:FieldOffsets)=1 := b.one_of_mem_closedBall
    (mem_closedBall_self b.rIn_pos.le)
  change originalNativeTargetWeight (physicalChartDomains O) N i.1
    (spacetimeChart (spacetimeChart.symm x))*b 0=_
  rw [spacetimeChart.apply_symm_apply,h,mul_one]

theorem original_actual_ambient_atlas_projection_data
    (S : RealTorusCinf PackedSectionSlot E) (Ax : RealTorusCinf (Fin 4) AC)
    (route : StandardLinearTorusRoute S Ax)
    (N : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (center : ∀ i : N.charts,i.1.center∈normalizedRing)
    (p : ChartParameters) (C : PhysicalDonorKernelCharts p)
    (X₀ : MovingInput→MovingInput) (R₀ : MovingInput→CorrectionBackgroundProfile)
    (Ω K : Set MovingInput) (oΩ : IsOpen Ω) (kC : IsCompact K) (kIn : K⊆Ω)
    (U₀ : Set E) (o₀ : IsOpen U₀) (h₀ : (0:E)∈U₀)
    (sx₀ : ContDiffOn ℝ ∞ X₀ Ω) (sr : ContDiffOn ℝ ∞ R₀ Ω)
    (phys : ∀ q∈Ω,∀ j,skewTraceless ((R₀ q j).2))
    (deck : ∀ q∈Ω,X₀ (q+angularPhysicalTranslation)=registeredDeck (X₀ q))
    (refJet : MapsTo (currentPackedForwardSite p X₀ (S.read (0:E)) R₀).physicalFourthJet K
      (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (seed : ∀ i : N.charts,MapsTo hNormalizedSite
      (closedBall i.1.center i.1.bump.rOut) (interior K)) :
    Nonempty (ActualAmbientAtlasProjectionData S Ax N p C X₀ R₀ Ω K U₀) := by
  classical
  obtain ⟨U,ε,b,D,oU,hU,sub,e0,ctr,ax,all⟩ :=
    original_construct_actual_common_ambient_donor_family S Ax route N
      (fun i : N.charts=>i.1) center p C X₀ (fun _=>R₀)
      (fun _=>Ω) (fun _=>K) (fun _=>oΩ) (fun _=>kC) (fun _=>kIn)
      U₀ o₀ h₀ (fun _=>sx₀) (fun _=>sr) (fun _=>phys) (fun _=>refJet) seed
  let nativeV : Set TorusCover := hNormalizedSite ⁻¹' interior K
  have openV : IsOpen nativeV :=
    isOpen_interior.preimage (spacetimeChart.symm.continuous.prodMk continuous_const)
  have sV : MapsTo hNormalizedSite nativeV Ω := fun _ h=>(interior_subset.trans kIn) h
  let B := actualFixedNativeDonorChartReference X₀ R₀ nativeV openV sV sx₀ sr
  let core (i : N.charts) := i.1.bump.rOut+ε
  let outer (i : N.charts) := i.1.bump.rOut+2*ε
  have dep (a : E) (ha : a∈U) (i : N.charts) := all a ha i
  have pData (a : E) (ha : a∈U) (i : N.charts) :
      (D a i).L.p=p ∧ (D a i).L.d=originalMaterialSpacetimeDirections ∧
      (D a i).L.X=actualPackedImmersion S X₀ a ∧ (D a i).L.R=R₀ ∧
      (D a i).region=interior K ∧
      (D a i).Ψ=commonPackedAxialAdvance S Ax a ∧ (D a i).Φ=commonPackedAxialInverse S Ax a ∧
      (D a i).dual=originalMaterialSpacetimeDual ∧
      (D a i).wgt=chartTransverseDonorWeight N i.1 (b i) ∧
      (D a i).center=i.1.center ∧ (D a i).radius=i.1.bump.rOut ∧ (D a i).slack=ε ∧
      (currentPackedForwardSite p X₀ (S.read a) R₀).Valid (interior K) ∧
      MapsTo (D a i).L.physicalFourthJet (D a i).region (ringWholeProfileGuard p C.profile C.decoder C.mark) ∧
      ∀ x∈closedBall i.1.center (core i),
        hNormalizedSite x∈interior K ∧
        hNormalizedSite (packedNativeAxialCover (S.read a) x)∈interior K := by
    obtain ⟨_,hp,hd,hx,hr,hv,hψ,hφ,he,_,hw,hc,hrad,hs,hval,hg,hsites⟩ := dep a ha i
    exact ⟨hp,hd,hx,hr,hv,hψ,hφ,he,hw,hc,hrad,hs,hval,hg,
      fun x hx=>⟨(hsites x hx).1,(hsites x hx).2.1⟩⟩
  have exactP (a : E) (ha : a∈U) (i : N.charts) := pData a ha i
  have sites (a : E) (ha : a∈U) (i : N.charts) (x : TorusCover)
      (hx : x∈closedBall i.1.center (core i)) :
      hNormalizedSite x∈interior K ∧
      hNormalizedSite (packedNativeAxialCover (S.read a) x)∈interior K := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := exactP a ha i
    exact h x hx
  have datum (a : E) (ha : a∈U) (i : N.charts) :
      (D a i).L.p=p ∧ (D a i).L.d=originalMaterialSpacetimeDirections ∧
      (D a i).L.X=actualPackedImmersion S X₀ a ∧ (D a i).L.R=R₀ ∧
      (D a i).region=interior K ∧
      (D a i).Ψ=commonPackedAxialAdvance S Ax a ∧ (D a i).Φ=commonPackedAxialInverse S Ax a ∧
      (D a i).dual=originalMaterialSpacetimeDual ∧
      (∀ x,(D a i).wgt (hNormalizedSite x)=originalNativeTargetWeight (physicalChartDomains O) N i.1 x) ∧
      (D a i).center=i.1.center ∧ (D a i).radius+(D a i).slack=core i ∧
      (currentPackedForwardSite p X₀ (S.read a) R₀).Valid (interior K) ∧
      MapsTo (D a i).L.physicalFourthJet (D a i).region (ringWholeProfileGuard p C.profile C.decoder C.mark) := by
    obtain ⟨hp,hd,hx,hr,hv,hψ,hφ,he,hw,hc,hrad,hs,hval,hg,_⟩ := exactP a ha i
    exact ⟨hp,hd,hx,hr,hv,hψ,hφ,he,fun x=>by rw [hw,original_native_slice_transverse_weight],
      hc,by rw [hrad,hs],hval,hg⟩
  have expand (i : N.charts) : i.1.bump.rOut≤core i := le_add_of_nonneg_right e0.le
  refine ⟨{
    U := U
    openU := oU
    zeroU := hU
    sub := sub
    D := D
    B := fun _=>B
    nativeV := fun _=>nativeV
    vOpen := fun _=>openV
    basisIn := fun _=>Subset.rfl
    core := core
    outer := outer
    margin := fun i=>by dsimp [core,outer]; linarith
    small := fun i=>(ctr i).2
    coreIn := fun i _ hx=>(sites 0 hU i _ hx).1
    donorWidth := ?_
    guard := ?_
    seedSites := ?_
    base := fun _ _ _=>rfl
    normals := ?_
    sameP := ?_
    sameD := ?_
    dual := ?_
    sameX := ?_
    sameΨ := ?_
    sameΦ := ?_
    smallAxial := fun a ha=>(ax a ha).1
    sameCenter := ?_
    weight := ?_
    padCenter := ?_
    padRadius := ?_
    valid := ?_
    sites := fun a ha i x hx=>sites a ha i x (closedBall_subset_closedBall (expand i) hx)
    padSites := ?_
    deckGerm := fun q hq=>oΩ.eventually_mem ((interior_subset.trans kIn) hq) |>.mono (fun _ h=>deck _ h)
    forwardRef := ?_ }⟩
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_,_⟩ := datum a ha i
    exact h.le
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := datum a ha i
    exact h
  · intro i x hx
    obtain ⟨_,_,_,_,h,_,_,_,_,_,_,_,_⟩ := datum 0 hU i
    rw [h]
    exact hx
  · intro a ha i y _ _
    obtain ⟨_,_,_,h,_,_,_,_,_,_,_,_,_⟩ := datum a ha i
    rw [h]
    rfl
  · exact fun a ha i=>(datum a ha i).1
  · exact fun a ha i=>(datum a ha i).2.1
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,_,h,_,_,_,_,_⟩ := datum a ha i
    exact h
  · exact fun a ha i=>(datum a ha i).2.2.1
  · intro a ha i
    obtain ⟨_,_,_,_,_,h,_,_,_,_,_,_,_⟩ := datum a ha i
    exact h
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,h,_,_,_,_,_,_⟩ := datum a ha i
    exact h
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,_,_,_,h,_,_,_⟩ := datum a ha i
    exact h
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,_,_,h,_,_,_,_⟩ := datum a ha i
    exact h
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,_,_,_,h,_,_,_⟩ := datum a ha i
    rw [h]
    exact center i
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_,_⟩ := datum a ha i
    rw [h]
    exact add_pos i.1.bump.rOut_pos e0
  · intro a ha i
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := datum a ha i
    exact h
  · intro a ha i c hc x hx
    obtain ⟨_,_,_,_,_,_,_,_,_,h,w,_,_⟩ := datum a ha i
    rw [h,w] at hx
    exact sites c hc i x hx
  · intro i x hx
    have ⟨q,m⟩ := sites 0 hU i x (closedBall_subset_closedBall (expand i) hx)
    let L := currentPackedForwardSite p X₀ (S.read (0:E)) R₀
    have hL : (D 0 i).L=L := (dep 0 hU i).1
    obtain ⟨hp,hd,_,_,region,_,_,_,_,_,_,v,g⟩ := datum 0 hU i
    have guard : MapsTo L.physicalFourthJet (interior K)
        (ringWholeProfileGuard L.p C.profile C.decoder C.mark) := by
      rw [hL,region] at g
      exact g
    obtain ⟨P,_,mark,_,_⟩ := L.original_current_valid_site_registers_fixed_correction_domains v guard
    have qΩ : hNormalizedSite x∈Ω := (interior_subset.trans kIn) q
    have mΩ : hNormalizedSite (packedNativeAxialCover (S.read (0:E)) x)∈Ω :=
      (interior_subset.trans kIn) m
    exact ⟨qΩ,mΩ,P.image_inside m,mark q⟩

#print axioms original_actual_ambient_atlas_projection_data
end SAQG.Sections.Gravity.Hamilton09
