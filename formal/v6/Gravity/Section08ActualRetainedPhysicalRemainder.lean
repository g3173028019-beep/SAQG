import Gravity.Section08ActualRetainedHingeResponse
import Gravity.Section08ActualRetainedEdgePathError
import Gravity.Section08ActualPartialStarTaylor

/-! The nonlinear Taylor coefficient of the actual partial atlas uses
the ORIGINAL signed short-edge energies and hinge areas. Its bound
contains genuine normalized geometry inputs, not equality of two
presumed nonlinear actions or an assumed weak limit. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 3500000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ψ : Coord→Coord}

def originalRetainedNormalizedEnergy (G : PhysicalGeodesicHistory R) (n : ℕ) (h : H n) (t a : ℝ) :
    Fin (((R.registry n).walk h).length)→EdgeData :=
  fun i=>((a^2)⁻¹) • G.squaredEdges n (R.incidentCell n h i) t

theorem original_actual_retained_normalized_defect (P : ActualOrientedLocalMesh R n K Ψ)
    (G : PhysicalGeodesicHistory R) (h : H n) (r : OriginalFullStarRetained R n K h) (t a : ℝ)
    (ha : a≠0)
    (strict : ∀ i,(actualHingePlane R n h).edgeTangentDet ((R.registry n).indexedIncidence h i).after
      (G.squaredEdges n (R.incidentCell n h i) t)≠0) :
    actualNormalizedLengthDefect (P.rechartedIncidence h r) (finRotate _) (G.pos n h) a
      (originalRetainedNormalizedEnergy G n h t a)=G.hingeDefect n h t := by
  have E (i : Fin (((R.registry n).walk h).length)) :
      a^2 • originalRetainedNormalizedEnergy G n h t a i=G.squaredEdges n (R.incidentCell n h i) t := by
    unfold originalRetainedNormalizedEnergy
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ha),one_smul]
  unfold actualNormalizedLengthDefect
  simp only [E]
  exact (P.original_actual_retained_hinge_response G h r t strict).2

theorem original_actual_retained_normalized_path_difference
    (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R) (h : H n)
    (r : OriginalFullStarRetained R n K h) (t a ρ C : ℝ) (ha : 0<a) (hC : 0≤C)
    (g : Coord→EdgeMetric Coord) (cg : Continuous g) (x : Coord)
    (path : ∀ i j k,|G.squaredEdges n (R.incidentCell n h i) t j k-
      physicalMoment (P.rechartedIncidence h r i).after g j k|≤C*a^4*ρ^2) :
    ‖originalRetainedNormalizedEnergy G n h t a-
      normalizedConstantMetricData (P.rechartedIncidence h r) a (g x)-
      normalizedPhysicalMomentDirection (P.rechartedIncidence h r) a (fun y=>g y-g x)‖≤C*a^2*ρ^2 := by
  have hB : 0≤C*a^2*ρ^2 := by positivity
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro j
  apply (pi_norm_le_iff_of_nonneg hB).2
  intro k
  let S := (P.rechartedIncidence h r i).after
  let e := S.vertex k-S.vertex j
  have cs : physicalMoment S (fun _=>g x) j k= g x e e := by
    unfold physicalMoment
    simp [intervalIntegral.integral_const,e]
  have dd : physicalMoment S (fun y=>g y-g x) j k=physicalMoment S g j k-g x e e := by
    have E := affineCell_moment_sub S g (fun _=>g x) cg continuous_const j k
    simp only [physicalMoment_normalize] at cs
    simp only [physicalMoment_normalize,E,mul_sub,cs]
  change ‖(a^2)⁻¹*G.squaredEdges n (R.incidentCell n h i) t j k-
    (a^2)⁻¹*g x e e-(a^2)⁻¹*physicalMoment S (fun y=>g y-g x) j k‖≤_
  rw [dd,show ∀ (l m k : ℝ),(a^2)⁻¹*l-(a^2)⁻¹*m-(a^2)⁻¹*(k-m)=(a^2)⁻¹*(l-k) from fun _ _ _=>by ring,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(a^2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (path i j k) (by positivity)).trans_eq (by field_simp [ha.ne'])

theorem actual_retained_physical_star_remainder
    (Star : ℕ) (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ)
    (hμ : 0<μ) (hAb : 0≤Ab) (hStep : 0≤Step) (hRef : 0≤RefB)
    (hRem : 0≤Rem) (hGeo : 0≤Geo) (hArea : 0≤AreaB) (hDel : 0≤AreaDelta) (hLin : 0≤LinB) :
    ∃ δ>0,∃ C≥0,∀ (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R)
      (h₀ : {h : H n // OriginalFullStarRetained R n K h}) (t a ρ : ℝ),0<a→0≤ρ→
      let h := h₀.1
      let r := h₀.2
      let X := P.rechartedIncidence h r
      let next := finRotate ((R.registry n).walk h).length
      let pos := G.pos n h
      ((R.registry n).walk h).length≤Star→
      (∀ i,(actualHingePlane R n h).edgeTangentDet ((R.registry n).indexedIncidence h i).after
        (G.squaredEdges n (R.incidentCell n h i) t)≠0)→
      (∀ i,if pos i then 0<SignedGramAngle.orientedArea ((R.registry n).indexedIncidence h i).ray
        ((R.registry n).indexedIncidence h (next i)).ray else SignedGramAngle.orientedArea
        ((R.registry n).indexedIncidence h i).ray ((R.registry n).indexedIncidence h (next i)).ray<0)→
      (∀ i,actualCircuitWedgeGramMap X next a i (flatNormalizedCircuitData X a)∈compactWedgeClass Cg μ)→
      (∀ i k l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame (P.rechartedPlane h r) a (X i).ray (X (next i)).ray k) l‖≤Ab)→
      (P.rechartedPlane h r).triangle.gram.det≠0→
      ∀ (g : Coord→EdgeMetric Coord) (_cg : Continuous g) (x : Coord)
      (_frozen : ActualLocalFrozenCircuit X next a (g x))
      (B : FlatDevelopedJet.LinearStrain) (_sym : ∀ y u v,B y u v=B y v u),
      let p := fun y=>g y-g x
      let l := originalRetainedNormalizedEnergy G n h t a
      let base := normalizedConstantMetricData X a (g x)
      let α := normalizedPhysicalMomentDirection X a (actualAffineStrain 0 B x)
      let M := normalizedPhysicalMomentDirection X a p
      let flatArea := (P.rechartedPlane h r).triangle.properArea
      let θ := P.activeChartDefect 1 p h₀
      RefB*ρ^2+Step*a*ρ≤δ→‖base-flatNormalizedCircuitData X a‖≤RefB*ρ^2→
      ‖l-base‖≤Step*a*ρ→‖M-α‖≤Rem*a^2→
      (∀ i j k,|G.squaredEdges n (R.incidentCell n h i) t j k-physicalMoment (X i).after g j k|≤Geo*a^4*ρ^2)→
      |G.hingeArea n h t|≤AreaB*a^2→|G.hingeArea n h t-flatArea|≤AreaDelta*a^2*ρ^2→|θ|≤LinB*a^2→
      |2*G.hingeArea n h t*G.hingeDefect n h t-2*flatArea*θ|≤C*ρ^2*a^4 := by
  obtain ⟨δ,hδ,C,hC,W⟩ := actual_active_star_original_remainder_from_literal_controls Star Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB
    hμ hAb hStep hRef hRem hGeo hArea hDel hLin
  refine ⟨δ,hδ,C,hC,?_⟩
  intro P G h₀ t a ρ ha hρ h r X next pos card strict sign prim coeff det g cg x frozen B sym
    p l base α M flatArea θ fit near delta tail paths area ad lin
  have one : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have ns (i : Fin (((R.registry n).walk h).length)) : if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0 := by
    have si := sign i
    have ne : SignedGramAngle.orientedArea ((R.registry n).indexedIncidence h i).ray
        ((R.registry n).indexedIncidence h (next i)).ray≠0 := by
      cases e : pos i
      · simp only [e,Bool.false_eq_true,ite_false] at si; exact si.ne
      · simp only [e,ite_true] at si; exact si.ne'
    have Q := P.original_oriented_wedge_on_original_branch h r i ne one
    cases e : pos i
    · simp only [e,Bool.false_eq_true,ite_false] at si ⊢; exact Q.2.mpr si
    · simp only [e,ite_true] at si ⊢; exact Q.1.mpr si
  have hp := original_actual_retained_normalized_path_difference P G h r t a ρ Geo ha hGeo g cg x paths
  have E := W X next pos a ρ ha hρ (by simpa using card) prim coeff
    (ActualOrientedLocalMesh.original_active_star_closed R n P h r one) ns det (g x) frozen B x sym p l
    (G.hingeArea n h t) flatArea fit near delta tail hp area ad lin
  rw [original_actual_retained_normalized_defect P G h r t a ha.ne' strict] at E
  exact E

#print axioms original_actual_retained_normalized_defect
#print axioms original_actual_retained_normalized_path_difference
#print axioms actual_retained_physical_star_remainder
end
end SAQG.Sections.Gravity.ReggeInterpolation
