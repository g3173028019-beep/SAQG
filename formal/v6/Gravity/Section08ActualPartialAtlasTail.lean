import Gravity.Section08ActualPartialSampledWeak

/-! Local chart occupancy and test clearance only have to hold once
the original mesh is fine compared with that radius. Reindexing is a
literal tail of the original physical cells and stars; it does not
replace or re-sample any observation. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 3100000

variable {Q T E H : ℕ→Type} (R : PhysicalFiniteRefinement Q T E H)

abbrev PhysicalFiniteRefinement.actualTail (N : ℕ) :
    PhysicalFiniteRefinement (fun n=>Q (n+N)) (fun n=>T (n+N)) (fun n=>E (n+N)) (fun n=>H (n+N)) where
  cell n := R.cell (n+N)
  fallback n := R.fallback (n+N)
  registry n := R.registry (n+N)
  face n := R.face (n+N)
  interiors_disjoint n := R.interiors_disjoint (n+N)

theorem PhysicalFiniteRefinement.actual_tail_hinge_sample (N : ℕ) (z : ∀ n,H n→Ref 2) (n : ℕ) (h : H (n+N)) :
    (R.actualTail N).hingeSample (fun k=>z (k+N)) n h=R.hingeSample z (n+N) h := rfl

def ActualOrientedLocalMesh.actualTail (N n : ℕ) {K : Q (n+N)→Prop} {Ψ : Coord→Coord}
    (P : ActualOrientedLocalMesh R (n+N) K Ψ) : ActualOrientedLocalMesh (R.actualTail N) n K Ψ where
  cellPath := P.cellPath
  facePath := P.facePath
  path := P.path
  pair := P.pair
  same_vertices := P.same_vertices
  future := P.future
  past := P.past

theorem ActualOrientedLocalMesh.actual_tail_reference (N n : ℕ) {K : Q (n+N)→Prop} {Ψ : Coord→Coord}
    (P : ActualOrientedLocalMesh R (n+N) K Ψ) (p : Coord→EdgeMetric Coord) (h : H (n+N)) :
    (P.actualTail R N n).actualChartLinearReferenceOnOriginal p h=P.actualChartLinearReferenceOnOriginal p h := rfl

variable [fq : ∀ n,Fintype (Q n)] [dfq : ∀ n,DecidableEq (Q n)] [fh : ∀ n,Fintype (H n)] [dfh : ∀ n,DecidableEq (H n)]

theorem original_actual_partial_sampled_weak_limit_after_finite_tail
    (K : ∀ n,Q n→Prop) (Ψ : Coord→Coord)
    [q : ∀ n,Fintype {q : Q n // K n q}] [dq : ∀ n,DecidableEq {q : Q n // K n q}]
    [f : ∀ n,Fintype ((R.face n).RetainedPair (K n))] [e : ∀ n,Fintype ((R.face n).RetainedExposed (K n))]
    [h : ∀ n,Fintype {h : H n // OriginalFullStarRetained R n (K n) h}]
    (P : ∀ n,ActualOrientedLocalMesh R n (K n) Ψ) (p : Coord→EdgeMetric Coord)
    (w sourceTest : Coord→ℝ) (z : ∀ n,H n→Ref 2) (a : ℕ→ℝ)
    (nonnegative : ∀ n,0≤a n) (vanishes : Tendsto a atTop (𝓝 0))
    (N : ℕ) (C : ActualPartialLinearChartData (R.actualTail N) (fun n=>K (n+N)) Ψ (fun n=>(P (n+N)).actualTail R N n)
      p w sourceTest (fun n=>z (n+N)) (fun n=>a (n+N))) :
    Tendsto (fun n=>∑ h : H n,sourceTest (R.hingeSample z n h)*(P n).actualChartLinearReferenceOnOriginal p h)
      atTop (𝓝 (invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground (fun y i j=>p y (axis i) (axis j)) x*w x))) := by
  let iq : ∀ n,Fintype (Q (n+N)) := fun n=>fq (n+N)
  let idq : ∀ n,DecidableEq (Q (n+N)) := fun n=>dfq (n+N)
  let ih : ∀ n,Fintype (H (n+N)) := fun n=>fh (n+N)
  let idh : ∀ n,DecidableEq (H (n+N)) := fun n=>dfh (n+N)
  let iq' : ∀ n,Fintype {q : Q (n+N) // K (n+N) q} := fun n=>q (n+N)
  let dq' : ∀ n,DecidableEq {q : Q (n+N) // K (n+N) q} := fun n=>dq (n+N)
  let if' : ∀ n,Fintype (((R.actualTail N).face n).RetainedPair (K (n+N))) := fun n=>f (n+N)
  let ie' : ∀ n,Fintype (((R.actualTail N).face n).RetainedExposed (K (n+N))) := fun n=>e (n+N)
  let ih' : ∀ n,Fintype {h : H (n+N) // OriginalFullStarRetained (R.actualTail N) n (K (n+N)) h} := fun n=>h (n+N)
  apply (tendsto_add_atTop_iff_nat N).mp
  exact @original_actual_partial_sampled_weak_limit (fun n=>Q (n+N)) (fun n=>T (n+N)) (fun n=>E (n+N)) (fun n=>H (n+N))
    (R.actualTail N) iq idq ih idh (fun n=>K (n+N)) Ψ iq' dq' if' ie' ih'
    (fun n=>(P (n+N)).actualTail R N n) p w sourceTest (fun n=>z (n+N)) (fun n=>a (n+N))
    (fun n=>nonnegative (n+N)) (vanishes.comp (tendsto_add_atTop_nat N)) C

#print axioms PhysicalFiniteRefinement.actual_tail_hinge_sample
#print axioms ActualOrientedLocalMesh.actual_tail_reference
#print axioms original_actual_partial_sampled_weak_limit_after_finite_tail
end
end SAQG.Sections.Gravity.ReggeInterpolation
