import RingSite
import RingLift
import SliceJet
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCKActualFirstOrder SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open Filter Set Matrix ContinuousLinearMap
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option autoImplicit false

open SAQG.Sections.Gravity.Smooth9.RingMask SAQG.Sections.Gravity.Hamilton09
open Moving9 Moving9.Site
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open scoped ContDiff

abbrev JointSpace := ℝ × MovingInput
def jointDirections (i : Fin 4) : JointSpace := (0,originalMaterialSpacetimeDirections i)
def jointCut (t : ℝ×ℝ) : JointSpace := (t.1,ringPoint t.2)
def insertTilt (δ : ℝ) (x : MovingInput) : JointSpace := (δ,x)
abbrev injTilt := ContinuousLinearMap.inr ℝ ℝ MovingInput

theorem tilt_diff (δ : ℝ) (x : MovingInput) : HasFDerivAt (insertTilt δ) injTilt x := by
  exact (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)

theorem cutContinuous : Continuous jointCut := by
  unfold jointCut ringPoint
  fun_prop

def Ready (p : ChartParameters) (X : MovingInput→MovingInput)
    (R : MovingInput→CorrectionBackgroundProfile) : Prop :=
  ∃ Ω K : Set MovingInput, IsOpen Ω ∧ IsCompact K ∧ K⊆Ω ∧
    ContDiffOn ℝ ∞ X Ω ∧ ContDiffOn ℝ ∞ R Ω ∧
    (∀ q∈Ω,∀ j,skewTraceless ((R q j).2)) ∧
    (∀ q∈Ω,X (q+angularPhysicalTranslation)=registeredDeck (X q)) ∧
    MapsTo (Site.mk p X R originalMaterialSpacetimeDirections).physicalFourthJet K
      (ringWholeProfileGuard p (exactAnalyticReferenceTarget p) (exactAnalyticReferenceTarget p) (exactAnalyticReferenceMark p)) ∧
    ∀ y ∈ initialAngularPeriod, ringPoint y ∈ interior K

theorem select_tilt {p : ChartParameters} (X : JointSpace→MovingInput)
    (R : JointSpace→CorrectionBackgroundProfile)
    (U : Set JointSpace) (oU : IsOpen U)
    (inc : ∀ y∈initialAngularPeriod,jointCut (0,y)∈U)
    (sx : ∀ q∈U,AnalyticAt ℝ X q)
    (sr : ContDiffOn ℝ ∞ R U)
    (phys : ∀ q∈U,∀ j,skewTraceless ((R q j).2))
    (deck : ∀ q∈U,X (q+(0,angularPhysicalTranslation))=registeredDeck (X q))
    (target : MapsTo X U (exactAnalyticReferenceTarget p))
    (mark : MapsTo (actualMovingMarkJet X (jointDirections 3)) U (exactAnalyticReferenceMark p))
    (base : ∀ y∈initialAngularPeriod,(Site.mk p X R jointDirections).BeforeAxialTilt (jointCut (0,y)))
    (e : ℝ) (n : ℕ) (he : e≠0) (hn : n≠0)
    (ax : ∀ᶠ δ in 𝓝[≠] (0:ℝ), ∀ y∈initialAngularPeriod,
      actualMovingMarkAxialDet p (X ∘ insertTilt δ) originalMaterialSpacetimeDirections (ringPoint y)= -(e*δ/(n:ℝ)))
    {r : ℝ} (hr : 0<r) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ|<r ∧ Ready p (X ∘ insertTilt δ) (R ∘ insertTilt δ) := by
  let L:= Site.mk p X R jointDirections
  have sm : ContDiffOn ℝ ∞ X U := fun q hq=>((sx q hq).contDiffAt.of_le le_top).contDiffWithinAt
  have hc : IsCompact initialAngularPeriod := isCompact_Icc
  have near : ∀ᶠ δ in 𝓝 (0:ℝ),∀ y∈initialAngularPeriod,jointCut (δ,y)∈U :=
    hc.eventually_forall_of_forall_eventually (fun y hy=>
      (cutContinuous.continuousAt (x:=(0,y))).tendsto.eventually (oU.mem_nhds (inc y hy)))
  have ax' : ∀ᶠ δ in 𝓝[≠] (0:ℝ),∀ y∈initialAngularPeriod,L.axial (jointCut (δ,y))= -(e*δ/(n:ℝ)) := by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,ax] with δ nd ad y hy
    have H:=nd y hy
    exact (affine_actual_axial_det_on_physical_pullback p X injTilt (insertTilt δ) (tilt_diff δ)
      originalMaterialSpacetimeDirections (ringPoint y) (sx _ H) (mark H)).symm.trans (ad y hy)
  obtain ⟨δ,d,dr,O,C,op,cc,cover,co,ou,_,guard⟩:=
    L.original_same_actual_tilted_ring_supplies_hamilton_collar jointCut hc cutContinuous oU inc sm sr
      phys target mark base e n he (by exact_mod_cast hn) ax' hr
  let f:=insertTilt δ
  have cf : ContDiff ℝ ∞ f := contDiff_const.prodMk contDiff_id
  have ho := op.preimage cf.continuous
  have compact : IsCompact (f ⁻¹' C) := by
    have eq : f ⁻¹' C = Prod.snd '' (C ∩ {z:JointSpace|z.1=δ}) := by
      ext q
      constructor
      · exact fun h=>⟨(δ,q),⟨h,rfl⟩,rfl⟩
      · rintro ⟨⟨t,v⟩,⟨h,heq⟩,rfl⟩
        change t=δ at heq
        subst t
        exact h
    rw [eq]
    exact (cc.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  refine ⟨δ,d,dr,f ⁻¹' O,f ⁻¹' C,ho,compact,preimage_mono co,sm.comp cf.contDiffOn
    (fun _ h=>ou h),sr.comp cf.contDiffOn (fun _ h=>ou h),fun q h=>phys _ (ou h),?_,?_,?_⟩
  · intro q h
    have E : f (q+angularPhysicalTranslation) = f q + (0,angularPhysicalTranslation) :=
      Prod.ext (add_zero δ).symm rfl
    exact (congrArg X E).trans (deck _ (ou h))
  · intro q h
    have D:=sliceJet (fun z=>(X z,R z)) injTilt f (tilt_diff δ) originalMaterialSpacetimeDirections
      4 oU (sm.prodMk sr) q (ou (co h))
    change actualCorrectionDirectionalJet originalMaterialSpacetimeDirections 4
      ((fun z=>(X z,R z)) ∘ f) q ∈ _
    rw [D]
    exact guard h
  · intro y hy
    exact mem_interior_iff_mem_nhds.mpr
      (cf.continuous.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp (cover ⟨y,hy,rfl⟩)))
#print axioms select_tilt
end
end SAQG.Sections.Gravity.MaterialExterior
