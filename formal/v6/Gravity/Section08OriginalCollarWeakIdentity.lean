import Gravity.Section08ActualRetainedCrossing

/-! Literal collar-local original linear Green identity. The selected
cells, crossed interior pairs, exterior tetrahedra, surviving closed
stars and original defect are all constructed from the same original
registered mesh, without arbitrary closure of any halo. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff Function
noncomputable section
set_option maxHeartbeats 2300000

variable {Q T E H : ℕ→Type} (R : PhysicalFiniteRefinement Q T E H) (n : ℕ)

def originalCellInCollar (c : Coord) (r : ℝ) (q : Q n) : Prop :=
  closedBall (R.cell n q).S.base (R.cell n q).S.h⊆ball c r

theorem original_retained_domain_covers_test_support (c : Coord) (s r a : ℝ) (margin : s+2*a≤r)
    (shape : ∀ q,(R.cell n q).S.h≤a) (φ : Coord→ℝ)
    (inside : tsupport φ⊆ball c s) (cover : tsupport φ⊆R.domain n) :
    tsupport φ⊆⋃ q : {q : Q n // originalCellInCollar R n c r q},(R.cell n q.1).S.physicalSimplex := by
  intro x hx
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (cover hx)
  have cball : x∈closedBall (R.cell n q).S.base (R.cell n q).S.h := by
    apply (R.cell n q).S.simplex_subset_ball
    rwa [←(R.cell n q).S.physicalSimplex_eq_registeredHull]
  have keep := original_affine_cell_retained_by_inner_ball c x s r a margin _ (shape q) (inside hx) cball
  exact Set.mem_iUnion.mpr ⟨⟨q,keep⟩,hq⟩

theorem original_collared_mesh_exact_tested_linear_defect
    [Fintype (Q n)] [Fintype (T n)] [Fintype (E n)] [∀ n,Fintype (H n)] [DecidableEq (H n)]
    (c : Coord) (s r a : ℝ) (margin : s+2*a≤r)
    (shape : ∀ q,(R.cell n q).S.h≤a) (φ : Coord→ℝ) (hφ : ContDiff ℝ 2 φ)
    (inside : tsupport φ⊆ball c s) (cover : tsupport φ⊆R.domain n)
    (exterior : ∀ e : E n,Disjoint (tsupport φ)
      (((R.cell n ((R.face n).occurrence (.inr e)).1).S.boundaryProperParam
        ((R.face n).occurrence (.inr e)).2).embed '' solid 3))
    (p : Coord→EdgeMetric Coord) (k : ComponentField)
    (hReg : ∀ q : {q : Q n // originalCellInCollar R n c r q},∀ i j,
      (fun x=>k x i j)=ᵐ[volume.restrict (R.cell n q.1).S.physicalSimplex]
        (fun _=>interpolant (R.cell n q.1).S p (axis i) (axis j))) :
    invariantVolumeFactor*weakFlatScalar inverseBackground k φ=
      (R.testedLinearHingeSum p φ n) := by
  classical
  let K := originalCellInCollar R n c r
  let D := R.registry n
  let M := R.face n
  let qc := fun q : {q : Q n // K q}=>(R.cell n q.1)
  let T' := M.RetainedPair K
  let E' := M.RetainedExposed K
  let H' := {h : H n // OriginalFullStarRetained R n K h}
  let qfin : Fintype {q : Q n // K q} := Fintype.ofFinite _
  let tfin : Fintype T' := by
    change Fintype {t : T n // K (M.occurrence (.inl (t,true))).1 ∧ K (M.occurrence (.inl (t,false))).1}
    exact Fintype.ofFinite _
  let efin : Fintype E' := by
    unfold E' MeshFaceIncidences.RetainedExposed
    exact Fintype.ofFinite _
  let hfin : Fintype H' := Fintype.ofFinite _
  let hdec : DecidableEq H' := fun a b=>a.instDecidableEq b
  let X := M.restrictCells K
  have disj : Pairwise (Disjoint on fun q=>interior (qc q).S.physicalSimplex) := by
    intro p q ne
    exact R.interiors_disjoint n (fun e=>ne (Subtype.ext e))
  have out (e : E') : Disjoint (tsupport φ)
      (((qc (X.occurrence (.inr e)).1).S.boundaryProperParam (X.occurrence (.inr e)).2).embed ''
        solid 3) := M.original_restricted_boundary_outside_support c s r a margin shape φ inside exterior e
  have W := original_support_local_mesh_weak_flux (fun t : T'=>D.A t.1) qc X disj p k hReg
    (originalRestrictedStarLabel R n K) (fun t i=>(D.incidence (t.1,i)).side)
    (fun h : H'=>(actualHingePlane R n h.1).triangle) φ hφ
    (original_restricted_star_exact_physical_vertices R n K)
    (original_restricted_halo_incidence_outside_support R n c s r a margin shape φ inside) out
  have C := original_retained_domain_covers_test_support R n c s r a margin shape φ inside cover
  rw [weakFlatScalarOn_eq_of_support _ _ _ _ C] at W
  rw [W]
  let f : H n→ℝ := fun h=>2*D.defect p h*(∫ x,φ x ∂(actualHingePlane R n h).triangle.measure)
  have closed_sum : (∑ h : H',2*activeLocalCrossing (fun t : T'=>D.A t.1)
      (originalRestrictedStarLabel R n K) (fun t i=>(D.incidence (t.1,i)).side) p h*
      (∫ x,φ x ∂(actualHingePlane R n h.1).triangle.measure))=∑ h : H',f h.1 := by
    apply Finset.sum_congr rfl
    intro h _
    have e := original_restricted_active_crossing_is_original_defect R n K p h
    exact congrArg (fun l : ℝ=>2*l*(∫ x,φ x ∂(actualHingePlane R n h.1).triangle.measure)) e
  rw [closed_sum]
  unfold PhysicalFiniteRefinement.testedLinearHingeSum
  change (∑ h : H',f h.1)=∑ h : H n,f h
  let ι : H'↪H n := ⟨fun h=>h.1,fun _ _ e=>Subtype.ext e⟩
  have fm : (Finset.univ : Finset H').map ι=Finset.univ.filter (OriginalFullStarRetained R n K) := by
    ext h
    rw [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨v,_,e⟩
      have q : v.1=h := e
      exact ⟨Finset.mem_univ _,q ▸ v.2⟩
    · rintro ⟨_,e⟩
      exact ⟨⟨h,e⟩,Finset.mem_univ _,rfl⟩
  have Eq : (∑ h : H',f h.1)=(∑ h ∈ (Finset.univ : Finset (H n)).filter
      (OriginalFullStarRetained R n K),f h) := by rw [←fm,Finset.sum_map]; rfl
  rw [Eq]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro h _ notmem
  have drop : ¬OriginalFullStarRetained R n K h := fun e=>notmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have Z := original_dropped_full_star_off_whole_test R n h c s r a margin shape φ inside drop
  unfold f
  rw [ProperParam.actual_test_zero_off_whole_image _ φ hφ.continuous Z,mul_zero]

#print axioms original_retained_domain_covers_test_support
#print axioms original_collared_mesh_exact_tested_linear_defect
end
end SAQG.Sections.Gravity.ReggeInterpolation
