import Gravity.ReggeMeshSelector
import Gravity.ReggePhysicalMeshClosure

/-! The exact finite Lorentz simplex identity is applied to the very
same changing physical mesh whose interpolants converge. The actual
tested hinge sums converge weakly, not via a supplied equality of
independent collar/continuum quantities. This is the linearized limit. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff Topology Function
noncomputable section
set_option maxHeartbeats 700000

structure PhysicalFiniteRefinement (Q T E H : ℕ → Type) where
  cell : ∀ n, Q n → SpacelikeCell4
  fallback : ∀ n, Q n
  registry : ∀ n, PhysicalDevelopedRegistry (T n) (H n)
  face : ∀ n, MeshFaceIncidences (Q n) (T n) (E n) (cell n) (registry n).A
  interiors_disjoint : ∀ n, Pairwise (Disjoint on fun q => interior ((cell n q).S.physicalSimplex))

variable {Q T E H : ℕ → Type}

def PhysicalFiniteRefinement.domain (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) : Set Coord :=
  ⋃ q, (R.cell n q).S.physicalSimplex

def PhysicalFiniteRefinement.select [∀ n, Fintype (Q n)]
    (R : PhysicalFiniteRefinement Q T E H) (n : ℕ) (x : Coord) : AffineCell :=
  selectPhysicalCell (R.fallback n) (fun q => (R.cell n q).S) x

structure PhysicalRefinementTest (R : PhysicalFiniteRefinement Q T E H)
    (patch : Set Coord) (φ : Coord → ℝ) (C : ℝ) where
  maxScale : ℕ → ℝ
  scale_nonnegative : ∀ n, 0≤maxScale n
  scale_tends_zero : Tendsto maxScale atTop (𝓝 0)
  support_in_domain : ∀ n, tsupport φ ⊆ R.domain n
  cell_ball_in_patch : ∀ n q, Metric.closedBall (R.cell n q).S.base (R.cell n q).S.h ⊆ patch
  cell_scale_bound : ∀ n q, (R.cell n q).S.h≤maxScale n
  inverse_shape_bound : ∀ n q, ‖((R.cell n q).S.frame.symm : Coord →L[ℝ] Coord)‖≤C
  support_interior : ∀ n (e : E n), Disjoint (tsupport φ)
    (((R.cell n ((R.face n).occurrence (.inr e)).1).S.boundaryProperParam
      ((R.face n).occurrence (.inr e)).2).embed '' solid 3)

/-- The paper's strengthening for uniformly strict spacelike branches
and bounded star size. These are explicit physical mesh hypotheses.
The linear weak limit itself needs only strict per-mesh admissibility. -/
structure UniformCausalShape (R : PhysicalFiniteRefinement Q T E H) where
  margin : ℝ
  margin_pos : 0<margin
  facet_strict : ∀ n q (f : Vtx) (u : Ref 3),
    margin*(R.cell n q).S.h^2*‖u‖^2≤
      lorentz (((R.cell n q).S.boundaryProperParam f).tangent u)
        (((R.cell n q).S.boundaryProperParam f).tangent u)
  maxStar : ℕ
  star_bound : ∀ n h, ((R.registry n).walk h).length≤maxStar

def PhysicalRefinementTest.toTestedRefinement [∀ n, Fintype (Q n)]
    {R : PhysicalFiniteRefinement Q T E H} {patch : Set Coord} {φ : Coord → ℝ} {C : ℝ}
    (A : PhysicalRefinementTest R patch φ C) : TestedRefinement R.select patch φ C where
  h := A.maxScale
  toZero := A.scale_tends_zero
  nonneg := A.scale_nonnegative
  geometry := by
    intro n x hx
    let q := firstRegion (R.fallback n) (fun q => (R.cell n q).S.physicalSimplex) x
    have he : R.select n x=(R.cell n q).S := rfl
    have hm : x∈(R.select n x).physicalSimplex :=
      selectPhysicalCell_contains (R.fallback n) (fun q => (R.cell n q).S) x (A.support_in_domain n hx)
    rw [(R.select n x).physicalSimplex_eq_registeredHull] at hm
    rw [he] at hm
    exact ⟨hm,A.cell_ball_in_patch n q,A.cell_scale_bound n q,A.inverse_shape_bound n q⟩

theorem PhysicalFiniteRefinement.measurable_interpolation [∀ n, Fintype (Q n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord → EdgeMetric Coord) (n : ℕ) (u v : Coord) :
    Measurable (fun x => selectedInterpolation R.select p n x u v) :=
  measurable_selectPhysicalInterpolation (R.fallback n) (fun q => (R.cell n q).S) p u v

theorem PhysicalFiniteRefinement.interpolation_ae_registered [∀ n, Fintype (Q n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord → EdgeMetric Coord)
    (n : ℕ) (q : Q n) (u v : Coord) :
    (fun x => selectedInterpolation R.select p n x u v)=ᵐ[volume.restrict (R.cell n q).S.physicalSimplex]
      (fun _ => interpolant (R.cell n q).S p u v) := by
  filter_upwards [selectPhysicalCell_ae (R.fallback n) (fun q => (R.cell n q).S)
    (R.interiors_disjoint n) q] with x hx
  exact congrArg (fun S : AffineCell => interpolant S p u v) hx

theorem weakFlatScalarOn_eq_of_support (D : Set Coord) (η : Fin 4→Fin 4→ℝ)
    (k : ComponentField) (φ : Coord → ℝ) (h : tsupport φ ⊆ D) :
    weakFlatScalarOn D η k φ=weakFlatScalar η k φ := by
  have he (a b i j : Fin 4) :
      (∫ x in D,k x i j*derivativeIn (axis b) (derivativeIn (axis a) φ) x)=
       ∫ x,k x i j*derivativeIn (axis b) (derivativeIn (axis a) φ) x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hφx : x∉tsupport φ := fun he => hx (h he)
    have hgx : x∉tsupport (derivativeIn (axis a) φ) :=
      fun he => hφx ((tsupport_fderiv_apply_subset ℝ (f:=φ) (axis a)) he)
    unfold derivativeIn
    have hh := fderiv_of_notMem_tsupport ℝ hgx
    change k x i j*(fderiv ℝ (derivativeIn (axis a) φ) x) (axis b)=0
    rw [hh]
    simp
  simp only [weakFlatScalarOn,weakFlatScalar,he]

def PhysicalFiniteRefinement.testedLinearHingeSum [∀ n, Fintype (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ) (n : ℕ) : ℝ :=
  ∑ h : H n, 2*(R.registry n).defect p h*
    (∫ x, φ x ∂(physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.measure)

theorem PhysicalRefinementTest.hingeSum_equal_bulk
    [∀ n, Fintype (Q n)] [∀ n, Fintype (T n)] [∀ n, Fintype (E n)]
    [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    {R : PhysicalFiniteRefinement Q T E H} {patch : Set Coord} {φ : Coord → ℝ} {C : ℝ}
    (A : PhysicalRefinementTest R patch φ C) (p : Coord → EdgeMetric Coord)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (n : ℕ) :
    R.testedLinearHingeSum p φ n=invariantVolumeFactor*weakFlatScalar inverseBackground
      (fun x i j => selectedInterpolation R.select p n x (axis i) (axis j)) φ := by
  have hR := mesh_exact_linearized_compact_interior (R.registry n) (R.cell n) (R.face n)
    (R.interiors_disjoint n) (fun x i j => selectedInterpolation R.select p n x (axis i) (axis j)) p
    (fun q i j => R.interpolation_ae_registered p n q (axis i) (axis j))
    φ ⟨hφ,hc⟩ (A.support_interior n)
  change invariantVolumeFactor*weakFlatScalarOn (R.domain n) inverseBackground
    (fun x i j => selectedInterpolation R.select p n x (axis i) (axis j)) φ=
      R.testedLinearHingeSum p φ n at hR
  rw [weakFlatScalarOn_eq_of_support _ _ _ _ (A.support_in_domain n)] at hR
  exact hR.symm

/-- Actual varying-mesh proper hinge pairing converges to the invariant
volume pairing of the smooth linearized scalar curvature. No convergence
of stationary solutions, nonsmooth metrics, or nonlinear variations is
claimed here. -/
theorem physical_bulk_linearized_weak_limit
    [∀ n, Fintype (Q n)] [∀ n, Fintype (T n)] [∀ n, Fintype (E n)]
    [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (patch : Set Coord) (φ : Coord → ℝ)
    (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (A : PhysicalRefinementTest R patch φ C) (p : Coord → EdgeMetric Coord)
    (hp : Continuous p)
    (hComp : ∀ i j : Fin 4, ContDiff ℝ 2 (fun x => p x (axis i) (axis j)))
    (hSym : ∀ x u v, p x u v=p x v u) (hLip : metricLipschitzOn p patch L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Tendsto (R.testedLinearHingeSum p φ) atTop
      (𝓝 (invariantVolumeFactor*
        (∫ x, classicalFlatScalar inverseBackground (fun y i j => p y (axis i) (axis j)) x*φ x))) := by
  have h := bulk_weak_interpolation inverseBackground R.select p patch φ L C hL hC
    hp hComp hSym hLip hφ hc A.toTestedRefinement
    (fun n i j => R.measurable_interpolation p n (axis i) (axis j))
  have he : R.testedLinearHingeSum p φ=fun n => invariantVolumeFactor*
    weakFlatScalar inverseBackground (fun x i j => selectedInterpolation R.select p n x (axis i) (axis j)) φ :=
    funext (A.hingeSum_equal_bulk p hφ hc)
  rw [he]
  exact tendsto_const_nhds.mul h

end
end SAQG.Sections.Gravity.ReggeInterpolation
