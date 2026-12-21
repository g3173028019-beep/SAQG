import Gravity.Section09HamiltonActualWindowDonors
import Gravity.Section09HamiltonPackedAxialGuard
import Gravity.Section09HamiltonDirectForwardPhysical
import Gravity.Section09MovingCompactJetRange
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! One physical ambient Valid window for the very same centered
charts and donor masks. Axial movement is controlled by the actual
packed C0 norm, while the exact fourth jets preserve every denominator. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 1800
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

variable {I J E AC : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup AC] [Module ℝ AC] [UniformSpace AC]
  {O : I→Set Spacetime}

private theorem common_positive_below {J : Type*} [Fintype J] (r : J→ℝ) (pos : ∀ i,0<r i) :
    ∃ ε>0,∀ i,ε≤r i := by
  have h : (⋂ i,Iio (r i))∈𝓝 (0:ℝ) :=
    Filter.iInter_mem.2 (fun i=>Iio_mem_nhds (pos i))
  obtain ⟨ρ,r0,R⟩ := Metric.mem_nhds_iff.mp h
  have e : ρ/2∈ball (0:ℝ) ρ := by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg (by positivity)]
    linarith
  exact ⟨ρ/2,by positivity,fun i=>(mem_iInter.mp (R e) i).le⟩

private theorem actual_native_site_ambient_continuous : Continuous hNormalizedSite :=
  spacetimeChart.symm.continuous.prodMk continuous_const

theorem original_centered_native_closed_balls_have_common_ambient_slack
    [Fintype J] (Cj : J→NativeMaskChart (physicalChartDomains O))
    (V : J→Set MovingInput) (oV : ∀ i,IsOpen (V i))
    (seed : ∀ i,MapsTo hNormalizedSite (closedBall (Cj i).center (Cj i).bump.rOut) (V i)) :
    ∃ ε>0,∀ i,
      (Cj i).bump.rOut+2*ε<1/2 ∧
        MapsTo hNormalizedSite (closedBall (Cj i).center ((Cj i).bump.rOut+2*ε)) (V i) := by
  have ex (i : J) : ∃ δ>0,
      closedBall (Cj i).center ((Cj i).bump.rOut+δ)⊆hNormalizedSite ⁻¹' V i := by
    have C := isCompact_closedBall (Cj i).center (Cj i).bump.rOut
    obtain ⟨δ,d0,H⟩ :=
      C.exists_cthickening_subset_open ((oV i).preimage actual_native_site_ambient_continuous) (seed i)
    rw [cthickening_closedBall d0.le (Cj i).bump.rOut_pos.le,add_comm] at H
    exact ⟨δ,d0,H⟩
  choose δ δpos H using ex
  let m (i : J) := min (δ i / 2) ((1/2-(Cj i).bump.rOut)/4)
  have mp (i : J) : 0<m i := lt_min (div_pos (δpos i) (by norm_num)) (by linarith [(Cj i).small])
  obtain ⟨ε,e0,e⟩ := common_positive_below m mp
  refine ⟨ε,e0,fun i=>⟨?_,?_⟩⟩
  · have h := (e i).trans (min_le_right _ _)
    linarith [(Cj i).small]
  · have h := (e i).trans (min_le_left _ _)
    exact fun _ hx=>H i (closedBall_subset_closedBall (by linarith) hx)

private theorem cover_of_axial (Φ : TorusCover→TorusCover) (q : MovingInput) :
    spacetimeChart (hActualAxialMap Φ q).1=Φ (spacetimeChart q.1) :=
  spacetimeChart.apply_symm_apply _

private theorem actual_offset_norm_close_site (q : MovingInput) (ε : ℝ) (ep : 0<ε)
    (h : dist q.2 (0:FieldOffsets)<ε) :
    dist q (hNormalizedSite (spacetimeChart q.1))<ε := by
  rw [hNormalizedSite,spacetimeChart.symm_apply_apply,Prod.dist_eq]
  change max (dist q.1 q.1) (dist q.2 (0:FieldOffsets))<ε
  rw [dist_self]
  exact max_lt ep h

/-- The ambient transverse cutoff is independent of state, including
its transverse radius. The pullback is contained by the actual forward
C0 bound and the true inverse relation on the four-dimensional slice. -/
theorem original_fixed_donor_transverse_cutoff_under_axial_cap
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (V : Set MovingInput) (oV : IsOpen V)
    (ε : ℝ)
    (pad : MapsTo hNormalizedSite (closedBall C.center (C.bump.rOut+ε)) V) :
    ∃ b : ContDiffBump (0:FieldOffsets), ∀ Ψ Φ : TorusCover→TorusCover,
      Function.LeftInverse Ψ Φ → (∀ x,dist (Ψ x) x≤ε) →
      transportedTargetSupport (hActualAxialMap Φ) (chartTransverseDonorWeight A C b)⊆V := by
  let P := hNormalizedSite '' closedBall C.center (C.bump.rOut+ε)
  have pc : IsCompact P := (isCompact_closedBall _ _).image actual_native_site_ambient_continuous
  obtain ⟨δ,d0,h⟩ := pc.exists_thickening_subset_open oV pad.image_subset
  let b : ContDiffBump (0:FieldOffsets) := ⟨δ/4,δ/2,by positivity,by linarith⟩
  let θ := originalNativeTargetWeight (physicalChartDomains O) A C
  let W := chartTransverseDonorWeight A C b
  have supp (q : MovingInput) (hq : q∈tsupport W) :
      spacetimeChart q.1∈closedBall C.center C.bump.rOut ∧ dist q.2 (0:FieldOffsets)<δ := by
    have projected := original_transverse_donor_target_support_projection θ b W (fun _=>rfl) q hq
    have bSup : q∈tsupport (fun z : MovingInput=>b z.2) := tsupport_mul_subset_right hq
    have H : q.2∈tsupport (b : FieldOffsets→ℝ) :=
      tsupport_comp_subset_preimage (b : FieldOffsets→ℝ) continuous_snd bSup
    rw [b.tsupport_eq] at H
    have hδ : b.rOut<δ := by change δ/2<δ; linarith
    exact ⟨original_native_target_weight_closed_support (physicalChartDomains O) A C projected,
      (mem_closedBall.mp H).trans_lt hδ⟩
  refine ⟨b,?_⟩
  intro Ψ Φ inv cap q hq
  have e0 : 0≤ε := dist_nonneg.trans (cap 0)
  apply h
  apply mem_thickening_iff.mpr
  refine ⟨hNormalizedSite (spacetimeChart q.1),?_,?_⟩
  · refine ⟨spacetimeChart q.1,?_,rfl⟩
    rcases hq with pulled | base
    · let y := hActualAxialMap Φ q
      have hy : y∈tsupport W := pulled
      have H : Ψ (spacetimeChart y.1)=spacetimeChart q.1 := by
        change Ψ (spacetimeChart (hActualAxialMap Φ q).1)=spacetimeChart q.1
        rw [cover_of_axial,inv]
      have D := (dist_triangle (Ψ (spacetimeChart y.1)) (spacetimeChart y.1) C.center).trans
        (add_le_add (cap _) (mem_closedBall.mp (supp y hy).1))
      rw [H,add_comm] at D
      exact mem_closedBall.mpr D
    · exact closedBall_subset_closedBall (le_add_of_nonneg_right e0) (supp q base).1
  · apply actual_offset_norm_close_site q δ d0
    rcases hq with pulled | base
    · have hy : hActualAxialMap Φ q∈tsupport W := pulled
      exact (supp _ hy).2
    · exact (supp q base).2

def originalAmbientPackedSite
    (S : RealTorusCinf PackedSectionSlot E) (p : ChartParameters) (X₀ : MovingInput→MovingInput)
    (R : J→MovingInput→CorrectionBackgroundProfile) (a : E) (i : J) : Site MovingInput :=
  currentPackedForwardSite p X₀ (S.read a) (R i)

/-- All actual donors use the same open state neighborhood about the
same packed reference, fixed ambient collars, and one uniform axial
cap. Fourth-jet continuity is the ordinary C4 observation on the
actual physical Site, not an independent coefficient table. -/
theorem original_common_current_ambient_donor_window
    [Fintype J]
    (S : RealTorusCinf PackedSectionSlot E) (Ax : RealTorusCinf (Fin 4) AC)
    (route : StandardLinearTorusRoute S Ax)
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (Cj : J→NativeMaskChart (physicalChartDomains O))
    (center : ∀ i,(Cj i).center∈normalizedRing)
    (p : ChartParameters) (C : PhysicalDonorKernelCharts p)
    (X₀ : MovingInput→MovingInput) (R : J→MovingInput→CorrectionBackgroundProfile)
    (V K : J→Set MovingInput) (oV : ∀ i,IsOpen (V i))
    (kC : ∀ i,IsCompact (K i)) (kIn : ∀ i,K i⊆V i)
    (U₀ : Set E) (o₀ : IsOpen U₀) (h₀ : (0:E)∈U₀)
    (sx : ∀ a i,ContDiffOn ℝ ∞ (originalAmbientPackedSite S p X₀ R a i).X (V i))
    (sr : ∀ i,ContDiffOn ℝ ∞ (R i) (V i))
    (phys : ∀ i q,q∈V i→∀ j,skewTraceless ((R i q j).2))
    (cjet : ∀ i,Continuous (fun a=>(originalAmbientPackedSite S p X₀ R a i).physicalFourthJetOn
      (kIn i) (oV i) (sx a i) (sr i)))
    (refJet : ∀ i,MapsTo (originalAmbientPackedSite S p X₀ R 0 i).physicalFourthJet (K i)
      (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (seed : ∀ i,MapsTo hNormalizedSite (closedBall (Cj i).center (Cj i).bump.rOut) (interior (K i))) :
    ∃ (U : Set E) (Kjet : J→Set ProfileJet4) (ε : ℝ) (b : J→ContDiffBump (0:FieldOffsets)),
      IsOpen U ∧ (0:E)∈U ∧ U⊆U₀ ∧ 0<ε ∧
      (∀ i,IsCompact (Kjet i) ∧ Kjet i⊆ringWholeProfileGuard p C.profile C.decoder C.mark) ∧
      (∀ i,(Cj i).center∈normalizedRing ∧ (Cj i).bump.rOut+2*ε<1/2) ∧
      (∀ a∈U,commonPackedAxialState S Ax a∈packedAxialSmallSet Ax ∧
        ‖Ax.jetOnUnitCell 0 (commonPackedAxialState S Ax a)‖≤ε) ∧
      ∀ a∈U,∀ i,
        (originalAmbientPackedSite S p X₀ R a i).Valid (interior (K i)) ∧
        MapsTo (originalAmbientPackedSite S p X₀ R a i).physicalFourthJet (K i) (Kjet i) ∧
        MapsTo (originalAmbientPackedSite S p X₀ R a i).physicalFourthJet (interior (K i))
          (ringWholeProfileGuard p C.profile C.decoder C.mark) ∧
        transportedTargetSupport (hActualAxialMap (commonPackedAxialInverse S Ax a))
          (chartTransverseDonorWeight A (Cj i) (b i))⊆interior (K i) ∧
        ∀ q∈closedBall (Cj i).center ((Cj i).bump.rOut+ε),
          hNormalizedSite q∈interior (K i) ∧
          hNormalizedSite (packedNativeAxialCover (S.read a) q)∈interior (K i) ∧
          hNormalizedSite (commonPackedAxialInverse S Ax a q)∈interior (K i) := by
  let L := originalAmbientPackedSite S p X₀ R
  let G := ringWholeProfileGuard p C.profile C.decoder C.mark
  have gO : IsOpen G := original_ring_whole_profile_guard_open p C.profile C.decoder C.mark
    C.profileOpen C.decoderOpen C.markOpen C.chart C.analytic C.markSmooth
  obtain ⟨ε,e0,pads⟩ := original_centered_native_closed_balls_have_common_ambient_slack Cj
    (fun i=>interior (K i)) (fun _=>isOpen_interior) seed
  have pad (i : J) : MapsTo hNormalizedSite
      (closedBall (Cj i).center ((Cj i).bump.rOut+ε)) (interior (K i)) :=
    fun _ h=>(pads i).2 (closedBall_subset_closedBall (by linarith) h)
  choose b support using (fun i : J=>original_fixed_donor_transverse_cutoff_under_axial_cap A
    (Cj i) (interior (K i)) isOpen_interior ε (pad i))
  let Uax := U₀∩commonPackedAxialGuard S Ax ε
  have axO : IsOpen Uax := o₀.inter (original_common_packed_axial_guard_open S Ax route ε)
  have ax0 : (0:E)∈Uax := ⟨h₀,original_common_packed_axial_guard_contains_reference S Ax ε e0⟩
  obtain ⟨U,Kjet,uO,u0,uA,kReg,hits⟩ :=
    Moving9.Site.original_actual_moving_compact_jet_range L 0 V K oV kC kIn sx (fun _=>sr)
      cjet (fun _=>G) (fun _=>gO) refJet axO ax0
  have axial (a : E) (ha : a∈U) :
      commonPackedAxialState S Ax a∈packedAxialSmallSet Ax ∧
      ‖Ax.jetOnUnitCell 0 (commonPackedAxialState S Ax a)‖≤ε :=
    ⟨(uA ha).2.1,(uA ha).2.2.le⟩
  refine ⟨U,Kjet,ε,b,uO,u0,uA.trans inter_subset_left,e0,kReg,
    (fun i=>⟨center i,(pads i).1⟩),axial,?_⟩
  intro a ha i
  have mapK := hits a ha i
  have IV : interior (K i)⊆V i := interior_subset.trans (kIn i)
  have mapG : MapsTo (L a i).physicalFourthJet (interior (K i)) G :=
    (mapK.mono_left interior_subset).mono_right (kReg i).2
  have va : (L a i).Valid (interior (K i)) :=
    (L a i).original_valid_of_current_physical_fourth_jet isOpen_interior
      ((sx a i).mono IV) ((sr i).mono IV) (fun q hq=>phys i q (IV hq))
      C.chart C.analytic C.markOpen C.markSmooth mapG
  have right := (original_actual_main_axial_inverse_bundle S Ax a (axial a ha).1).2.1
  have dx (q : TorusCover) := original_common_axial_two_displacements S Ax a
    (axial a ha).1 ε (axial a ha).2 q
  refine ⟨va,mapK,mapG,support i _ _ right (fun q=>(dx q).1),?_⟩
  intro q hq
  have close (y : TorusCover) (hy : dist y q≤ε) : hNormalizedSite y∈interior (K i) := by
    apply (pads i).2
    apply mem_closedBall.mpr
    have E := (dist_triangle y q (Cj i).center).trans (add_le_add hy (mem_closedBall.mp hq))
    linarith
  refine ⟨pad i hq,?_,close _ (dx q).2⟩
  rw [←original_common_packed_axial_advance_is_true S Ax a]
  exact close _ (dx q).1

#print axioms original_centered_native_closed_balls_have_common_ambient_slack
#print axioms original_fixed_donor_transverse_cutoff_under_axial_cap
#print axioms original_common_current_ambient_donor_window
end SAQG.Sections.Gravity.Hamilton09
