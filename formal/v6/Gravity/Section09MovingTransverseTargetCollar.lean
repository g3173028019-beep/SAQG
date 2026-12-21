import Gravity.Section09MovingTargetAtlas
import Gravity.Section09MovingNativeMaskCollar

/-! A single transverse bump gives an ambient cutoff for the original
four-dimensional native masks. Shrink the compact-open neighborhood of
the reference state before choosing active coefficients, not the cutoff
separately at each state. -/
noncomputable section
open Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9

section Support

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

private theorem transverse_mul_support (w : E → ℝ) (b : F → ℝ)
    {K : Set E} {D : Set F} (k : IsClosed K) (d : IsClosed D)
    (hw : Function.support w ⊆ K) (hb : Function.support b ⊆ D) :
    tsupport (fun x : E × F => w x.1 * b x.2) ⊆ K ×ˢ D := by
  apply closure_minimal _ (k.prod d)
  intro x hx
  have nz : w x.1 * b x.2 ≠ 0 := Function.mem_support.mp hx
  exact ⟨hw (Function.mem_support.mpr (left_ne_zero_of_mul nz)),
    hb (Function.mem_support.mpr (right_ne_zero_of_mul nz))⟩

private theorem near_zero_slice [Zero F] (q : E × F) {ε : ℝ} (h : 0 < ε)
    (d : dist q.2 0 < ε) : dist q (q.1,0) < ε := by
  rw [Prod.dist_eq]
  change max (dist q.1 q.1) (dist q.2 (0:F)) < ε
  rw [dist_self]
  exact max_lt h d

end Support

variable {I : Type*} {O : I→Set Spacetime}

private theorem native_target_lift_support
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (b : ContDiffBump (0:FieldOffsets))
    {q : MovingInput}
    (h : q∈tsupport (fun s : MovingInput =>
      originalNativeTargetWeight (physicalChartDomains O) A C (cover spacetimeChart s)*b s.2)) :
    (q.1,(0:FieldOffsets))∈actualNativeMaskSites C ∧ q.2∈closedBall (0:FieldOffsets) b.rOut := by
  let S : Set Coord := closedBall C.center C.bump.rOut
  let w : Coord → ℝ := originalNativeTargetWeight (physicalChartDomains O) A C
  have hw : tsupport w ⊆ S :=
    original_native_target_weight_closed_support (physicalChartDomains O) A C
  have hbase : Function.support (fun x : Spacetime => w (spacetimeChart x)) ⊆
      spacetimeChart ⁻¹' S := by
    intro x hx
    change spacetimeChart x ∈ S
    apply hw
    exact subset_tsupport w (Function.mem_support.mpr (Function.mem_support.mp hx))
  have hb : Function.support (b : FieldOffsets → ℝ) ⊆ closedBall 0 b.rOut := by
    rw [b.support_eq]
    exact ball_subset_closedBall
  change q∈tsupport (fun s : Spacetime × FieldOffsets => w (spacetimeChart s.1)*b s.2) at h
  have H := transverse_mul_support (fun x : Spacetime => w (spacetimeChart x))
    (b : FieldOffsets → ℝ) (isClosed_closedBall.preimage spacetimeChart.continuous)
    isClosed_closedBall hbase hb h
  have hk : spacetimeChart q.1∈S := H.1
  refine ⟨⟨spacetimeChart q.1,hk,?_⟩,H.2⟩
  change (spacetimeChart.symm (spacetimeChart q.1), (0:FieldOffsets))=(q.1,0)
  rw [spacetimeChart.symm_apply_apply]

private theorem native_axial_return (ψ Φ : Coord→Coord) (inv : Function.LeftInverse ψ Φ)
    (q : MovingInput) : hActualAxialMap ψ (hActualAxialMap Φ q) = q := by
  change (spacetimeChart.symm
    (ψ (spacetimeChart (spacetimeChart.symm (Φ (spacetimeChart q.1))))),q.2)=q
  rw [spacetimeChart.apply_symm_apply,inv _,spacetimeChart.symm_apply_apply]

private theorem native_axial_zero_slice (ψ : Coord→Coord) (q : MovingInput) :
    hActualAxialMap ψ (q.1,0) = ((hActualAxialMap ψ q).1,0) := rfl

/-- One state-independent transverse multiplier, equal to one on the
native slice and an open offset neighborhood of it. The field p is the actual
forward observation on the exact compact mask sites. After shrinking the
common Valid window, both the unretreated and pulled target supports fit
in that same ambient collar at every nearby state. -/
theorem original_moving_native_target_transverse_collar
    {B : Type*} [TopologicalSpace B]
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (V : Set MovingInput) (hV : IsOpen V)
    (ref : B) (U₀ : Set B) (Uo : IsOpen U₀) (refU : ref∈U₀)
    (ψ Φ : B→Coord→Coord)
    (p : B→C(actualNativeMaskSites C,MovingInput)) (pc : Continuous p)
    (pRead : ∀ u (q : actualNativeMaskSites C), p u q=hActualAxialMap (ψ u) q)
    (inv : ∀ u∈U₀, Function.LeftInverse (ψ u) (Φ u))
    (base : actualNativeMaskSites C⊆V)
    (advance : MapsTo (hActualAxialMap (ψ ref)) (actualNativeMaskSites C) V) :
    ∃ U : Set B, IsOpen U ∧ ref∈U ∧ U⊆U₀ ∧
      ∃ b : ContDiffBump (0:FieldOffsets), ∃ θ : MovingInput→ℝ,
      (∀ q,θ q=originalNativeTargetWeight (physicalChartDomains O) A C (cover spacetimeChart q)*b q.2) ∧
      ContDiff ℝ ∞ θ ∧
      (∀ q : MovingInput, q.2∈closedBall (0:FieldOffsets) b.rIn →
        θ q=originalNativeTargetWeight (physicalChartDomains O) A C (cover spacetimeChart q)) ∧
      ∀ u∈U, transportedTargetSupport (hActualAxialMap (Φ u)) θ⊆V := by
  let K := actualNativeMaskSites C
  have Kc : IsCompact K := actual_native_mask_sites_compact C
  let : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  let W : Set MovingInput := K ∪ range (p ref)
  have Wc : IsCompact W := Kc.union (isCompact_range (p ref).continuous)
  have Wv : W⊆V := union_subset base (by
    rintro _ ⟨q,rfl⟩
    rw [pRead ref q]
    exact advance q.2)
  obtain ⟨ε,hε,Uε⟩ := Wc.exists_thickening_subset_open hV Wv
  let r := ε/2
  have hr : 0<r := by dsimp [r]; positivity
  let V' : Set MovingInput := thickening r W
  have WV : W⊆V' := self_subset_thickening hr W
  let P : Set C(K,MovingInput) := {f | range f ⊆ V'}
  have Po : IsOpen P := ContinuousMap.isOpen_setOfPred_range_subset isOpen_thickening
  let U : Set B := U₀ ∩ p ⁻¹' P
  have Uc : IsOpen U := Uo.inter (Po.preimage pc)
  have Um : ref∈U := ⟨refU,fun _ hx=>WV (Or.inr hx)⟩
  let b : ContDiffBump (0:FieldOffsets) := ⟨r/4,r/2,by positivity,by linarith⟩
  let w := originalNativeTargetWeight (physicalChartDomains O) A C
  let θ : MovingInput→ℝ := fun q=>w (cover spacetimeChart q)*b q.2
  have smooth : ContDiff ℝ ∞ θ :=
    ((original_native_target_weight_smooth (physicalChartDomains O) A C).comp
      (cover spacetimeChart).contDiff).mul (b.contDiff.comp contDiff_snd)
  have close (q : MovingInput) (hq : q.2∈closedBall (0:FieldOffsets) b.rOut) :
      dist q (q.1,0)<r := by
    have br : b.rOut<r := by change r/2<r; linarith
    exact near_zero_slice q hr ((mem_closedBall.mp hq).trans_lt br)
  have inner : thickening r V' ⊆ V := by
    apply (thickening_thickening_subset r r W).trans
    have E : r+r=ε := by dsimp [r]; ring
    rw [E]
    exact Uε
  refine ⟨U,Uc,Um,inter_subset_left,b,θ,fun _=>rfl,smooth,?_,?_⟩
  · intro q hq
    change w (cover spacetimeChart q)*b q.2=_
    rw [b.one_of_mem_closedBall hq,mul_one]
  · intro u hu q hq
    apply inner
    apply mem_thickening_iff.mpr
    rcases hq with h | h
    · let y := hActualAxialMap (Φ u) q
      have hy : y∈tsupport θ := h
      have hy' := native_target_lift_support A C b hy
      have mapped : hActualAxialMap (ψ u) (y.1,0) ∈ V' := by
        have rangeU : range (p u) ⊆ V' := hu.2
        have mem : p u ⟨(y.1,0),hy'.1⟩∈V' := rangeU (mem_range_self _)
        rwa [pRead] at mem
      have ret : hActualAxialMap (ψ u) y=q := native_axial_return (ψ u) (Φ u) (inv u hu.1) q
      have eq : hActualAxialMap (ψ u) (y.1,0)=(q.1,0) := by
        rw [native_axial_zero_slice,ret]
      have d : q.2∈closedBall (0:FieldOffsets) b.rOut := hy'.2
      rw [eq] at mapped
      exact ⟨(q.1,0),mapped,close q d⟩
    · have hs : q∈tsupport θ := h
      have hx := native_target_lift_support A C b hs
      exact ⟨(q.1,0),WV (Or.inl hx.1),close q hx.2⟩

/-- All registered active masks at once, starting directly from the two
physical observations used by the common Valid collar theorem. The masks
are fixed on the intersection of their shrunken state neighborhoods. -/
theorem original_all_moving_native_target_transverse_collars
    {B J : Type*} [TopologicalSpace B] [Fintype J]
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (Cj : J→NativeMaskChart (physicalChartDomains O))
    (L : B→J→Site MovingInput) (V : J→Set MovingInput) (hV : ∀ i,IsOpen (V i))
    (ref : B) (U₀ : Set B) (Uo : IsOpen U₀) (refU : ref∈U₀)
    (valid : ∀ u∈U₀,∀ i,(L u i).Valid (V i))
    (ψ Φ : B→J→Coord→Coord)
    (pc : ∀ u i,ContinuousOn (hActualAxialMap (ψ u i)) (actualNativeMaskSites (Cj i)))
    (fc : ∀ u i,ContinuousOn (hActualAxialMap (Φ u i)) (actualNativeMaskSites (Cj i)))
    (obs : ∀ i, Continuous (fun u=>Site.physicalTwoSitesOn
      (hActualAxialMap (ψ u i)) (hActualAxialMap (Φ u i)) (pc u i) (fc u i)))
    (inv : ∀ u∈U₀,∀ i,Function.LeftInverse (ψ u i) (Φ u i))
    (base : ∀ i,actualNativeMaskSites (Cj i)⊆V i)
    (advance : ∀ i,MapsTo (hActualAxialMap (ψ ref i)) (actualNativeMaskSites (Cj i)) (V i)) :
    ∃ U : Set B, IsOpen U ∧ ref∈U ∧ U⊆U₀ ∧
      ∃ b : J→ContDiffBump (0:FieldOffsets), ∃ θ : J→MovingInput→ℝ,
      (∀ i q,θ i q=originalNativeTargetWeight (physicalChartDomains O) A (Cj i)
        (cover spacetimeChart q)*b i q.2) ∧
      (∀ i,ContDiff ℝ ∞ (θ i)) ∧
      (∀ i (q : MovingInput), q.2∈closedBall (0:FieldOffsets) (b i).rIn →
        θ i q=originalNativeTargetWeight (physicalChartDomains O) A (Cj i) (cover spacetimeChart q)) ∧
      ∀ u∈U,∀ i,(L u i).Valid (V i) ∧
        transportedTargetSupport (hActualAxialMap (Φ u i)) (θ i)⊆V i := by
  classical
  let fst : C(MovingInput×MovingInput,MovingInput) := ⟨Prod.fst,continuous_fst⟩
  let p (i : J) (u : B) : C(actualNativeMaskSites (Cj i),MovingInput) :=
    fst.comp (Site.physicalTwoSitesOn (hActualAxialMap (ψ u i))
      (hActualAxialMap (Φ u i)) (pc u i) (fc u i))
  have cp (i : J) : Continuous (p i) := (ContinuousMap.continuous_postcomp fst).comp (obs i)
  have results (i : J) := original_moving_native_target_transverse_collar A (Cj i)
    (V i) (hV i) ref U₀ Uo refU (fun u=>ψ u i) (fun u=>Φ u i) (p i) (cp i)
    (fun _ _=>rfl) (fun u hu=>inv u hu i) (base i) (advance i)
  choose W wo wr _ b θ literal smooth inner supp using results
  let U := U₀∩⋂ i,W i
  refine ⟨U,Uo.inter (isOpen_iInter_of_finite wo),⟨refU,mem_iInter.mpr wr⟩,
    inter_subset_left,b,θ,literal,smooth,inner,?_⟩
  intro u hu i
  exact ⟨valid u hu.1 i,supp i u (mem_iInter.mp hu.2 i)⟩

#print axioms original_moving_native_target_transverse_collar
#print axioms original_all_moving_native_target_transverse_collars
end SAQG.Sections.Gravity.Smooth9.RingMask
