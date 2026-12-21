import Gravity.Section09MovingLiteralValid
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.LocallyCompact

/-! Compact-uniform openness on the actual direct (non-Fourier) family.
Only fixed supports, their two moving images and local genuine smooth jets
are observed. Any seam-compatible subspace keeps that same open set. -/
noncomputable section
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- This is restriction of the actual fourth directional jet of the current
immersion and carried smooth normal field. Its coordinates are not independently
varied. The chart reconstruction is part of the current Site. -/
def physicalFourthJetOn (L : Site H) {K O : Set H}
    (hK : K⊆O) (hO : IsOpen O) (X : ContDiffOn ℝ ∞ L.X O)
    (R : ContDiffOn ℝ ∞ L.R O) : C(K,ProfileJet4) :=
  ⟨fun x=>L.physicalFourthJet x,
    continuousOn_iff_continuous_domRestrict.mp
      ((original_actual_directional_jet_smooth L.d (fun x=>(L.X x,L.R x)) 4
        hO (X.prodMk R)).continuousOn.mono hK)⟩

/-- Both real maps, evaluated on exactly the compact supported sites. The
physical inverse relation, when imposed, is not replaced by a formal shift. -/
def physicalTwoSitesOn {S : Set H} (ψ Φ : H→H)
    (p : ContinuousOn ψ S) (f : ContinuousOn Φ S) : C(S,H×H) :=
  ⟨fun x=>(ψ x,Φ x),continuousOn_iff_continuous_domRestrict.mp (p.prodMk f)⟩

/-- The strict reference admits a genuine compact collar of the source
support and its forward and backward images, inside the open real window. -/
theorem original_reference_compact_physical_collar [LocallyCompactSpace H]
    (L : Site H) {O S : Set H} (ψ Φ : H→H)
    (hO : IsOpen O) (hS : IsCompact S) (sc : S⊆O)
    (psi : ContinuousOn ψ S) (phi : ContinuousOn Φ S)
    (pin : MapsTo ψ S O) (fin : MapsTo Φ S O)
    (X : ContDiffOn ℝ ∞ L.X O) (R : ContDiffOn ℝ ∞ L.R O)
    {G : Set ProfileJet4} (gOpen : IsOpen G)
    (same : MapsTo L.physicalFourthJet ((S∪ψ '' S)∪Φ '' S) G) :
    ∃ K, IsCompact K ∧ ((S∪ψ '' S)∪Φ '' S)⊆interior K ∧ K⊆O ∧
      MapsTo L.physicalFourthJet K G := by
  let A := (S∪ψ '' S)∪Φ '' S
  let U := O ∩ L.physicalFourthJet ⁻¹' G
  have cA : IsCompact A := (hS.union (hS.image_of_continuousOn psi)).union
    (hS.image_of_continuousOn phi)
  have c : ContinuousOn L.physicalFourthJet O :=
    (original_actual_directional_jet_smooth L.d (fun x=>(L.X x,L.R x)) 4
      hO (X.prodMk R)).continuousOn
  have uOpen : IsOpen U := c.isOpen_inter_preimage hO gOpen
  have ao : A⊆O := union_subset (union_subset sc pin.image_subset) fin.image_subset
  obtain ⟨K,kc,ha,hk⟩ := exists_compact_between cA uOpen
    (show A⊆U from fun _ h=>⟨ao h,same h⟩)
  exact ⟨K,kc,ha,fun _ hx=>(hk hx).1,fun _ hx=>(hk hx).2⟩

variable {A : Type*} [Fintype A]
variable {B : Type*} [TopologicalSpace B]

/-- Fixed collars, one common open set of physical base states. Continuity is
with respect to the displayed compact chart observations of order four for X
and order zero for the two sites. Consequently this theorem also applies to
the pullback of their compact-open topology, and to every finer topology
(such as the smooth compact-open topology). -/
theorem original_actual_moving_common_valid_collar
    (L : B → A → Site H) (ref : B) (p : A→ChartParameters)
    (sameP : ∀ b i,(L b i).p=p i)
    (O K S : A→Set H) (hO : ∀ i,IsOpen (O i))
    (kc : ∀ i,IsCompact (K i)) (sc : ∀ i,IsCompact (S i))
    (ki : ∀ i,K i⊆O i) (si : ∀ i,S i⊆interior (K i))
    (X : ∀ b i,ContDiffOn ℝ ∞ (L b i).X (O i))
    (R : ∀ b i,ContDiffOn ℝ ∞ (L b i).R (O i))
    (phys : ∀ b i q,q∈O i → ∀ j,skewTraceless ((L b i).R q j).2)
    (ψ Φ : B→A→H→H) (pc : ∀ b i,ContinuousOn (ψ b i) (S i))
    (fc : ∀ b i,ContinuousOn (Φ b i) (S i))
    (D E : A→Set MovingInput) (M : A→Set (MovingInput×MovingInput))
    (Do : ∀ i,IsOpen (D i)) (Eo : ∀ i,IsOpen (E i)) (Mo : ∀ i,IsOpen (M i))
    (F : ∀ i,SmoothPhysicalProfileChart (p i) (D i))
    (decode : ∀ i q,q∈E i →
      AnalyticFieldAt (movingLaboratory (p i)) (movingU (p i)) (movingInv (p i)) q)
    (mark : ∀ i,ContDiffOn ℝ ∞ (movingActualMark (p i)) (M i))
    (cjet : ∀ i, Continuous (fun b=>(L b i).physicalFourthJetOn (ki i) (hO i) (X b i) (R b i)))
    (csites : ∀ i,Continuous (fun b=>physicalTwoSitesOn (ψ b i) (Φ b i) (pc b i) (fc b i)))
    (refJet : ∀ i,MapsTo (L ref i).physicalFourthJet (K i) (ringWholeProfileGuard (p i) (D i) (E i) (M i)))
    (refψ : ∀ i,MapsTo (ψ ref i) (S i) (interior (K i)))
    (refΦ : ∀ i,MapsTo (Φ ref i) (S i) (interior (K i))) :
    ∃ U : Set B, IsOpen U ∧ ref∈U ∧ ∀ b∈U,∀ i,
      (L b i).Valid (interior (K i)) ∧ (∀ q∈interior (K i),(L b i).Domain q) ∧
      S i⊆interior (K i) ∧ MapsTo (ψ b i) (S i) (interior (K i)) ∧
      MapsTo (Φ b i) (S i) (interior (K i)) := by
  let G (i : A) := ringWholeProfileGuard (p i) (D i) (E i) (M i)
  let V (i : A) := interior (K i)
  let J (i : A) := fun b=>(L b i).physicalFourthJetOn (ki i) (hO i) (X b i) (R b i)
  let W (i : A) := fun b=>physicalTwoSitesOn (ψ b i) (Φ b i) (pc b i) (fc b i)
  let U (i : A) := J i ⁻¹' {f | MapsTo f univ (G i)} ∩
    W i ⁻¹' {f | MapsTo f univ (V i ×ˢ V i)}
  have gok (i : A) : IsOpen (G i) := original_ring_whole_profile_guard_open _ _ _ _
    (Do i) (Eo i) (Mo i) (F i) (decode i) (mark i)
  have Uo (i : A) : IsOpen (U i) := by
    let : CompactSpace (K i) := isCompact_iff_compactSpace.mp (kc i)
    let : CompactSpace (S i) := isCompact_iff_compactSpace.mp (sc i)
    exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (gok i)).preimage (cjet i)).inter
      ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (isOpen_interior.prod isOpen_interior)).preimage (csites i))
  have refU (i : A) : ref∈U i :=
    ⟨fun q _=>refJet i q.2,fun q _=>⟨refψ i q.2,refΦ i q.2⟩⟩
  refine ⟨⋂ i,U i,isOpen_iInter_of_finite Uo,mem_iInter.mpr refU,?_⟩
  intro b hb i
  have bi := mem_iInter.mp hb i
  change MapsTo (J i b) univ (G i) ∧ MapsTo (W i b) univ (V i ×ˢ V i) at bi
  have hVO : V i⊆O i := interior_subset.trans (ki i)
  have Vr (q : H) (hq : q∈V i) : (L b i).physicalFourthJet q∈G i :=
    bi.1 (x:=⟨q,interior_subset hq⟩) (mem_univ _)
  have native : (L b i).Valid (V i) := by
    have pe := sameP b i
    apply original_valid_of_current_physical_fourth_jet (L b i) isOpen_interior
      ((X b i).mono hVO) ((R b i).mono hVO) (fun q hq=>phys b i q (hVO hq))
      (D:=D i) (E:=E i) (B:=M i)
    · rw [pe]; exact F i
    · rw [pe]; exact decode i
    · exact Mo i
    · rw [pe]; exact mark i
    · rw [pe]; exact Vr
  exact ⟨native,fun q hq=>(native.2 q hq).1,si i,
    fun _ hq=>(bi.2 (x:=⟨_,hq⟩) (mem_univ _)).1,
    fun _ hq=>(bi.2 (x:=⟨_,hq⟩) (mem_univ _)).2⟩

#print axioms original_reference_compact_physical_collar
#print axioms original_actual_moving_common_valid_collar
end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
