import Gravity.Section08ActualPartialChartQuadrature
import Gravity.Section08ActualRetainedPhysicalRemainder
import Gravity.Section08ActualChartedExterior
import Gravity.Section08RestrictedAtlasReference

/-! Fixed-radius linear comparison is now sampled on the same actual
original physical hinge indices, by zero extension from actual active
retained chart stars. The full original index set is only an index;
its exterior and open halo do not carry fake chart defect data. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology Function ContDiff
noncomputable section
set_option maxHeartbeats 3400000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

protected def ActualOrientedLocalMesh.actualChartLinearReference
    {n : ℕ} {K : Q n→Prop} {Ψ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ψ)
    (p : Coord→EdgeMetric Coord) (h : {h : H n // OriginalFullStarRetained R n K h}) : ℝ :=
  2*(P.rechartedPlane h.1 h.2).triangle.properArea*P.activeChartDefect 1 p h

protected def ActualOrientedLocalMesh.actualChartLinearReferenceOnOriginal
    {n : ℕ} {K : Q n→Prop} {Ψ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ψ)
    (p : Coord→EdgeMetric Coord) (h : H n) : ℝ := by
  classical
  exact if r : OriginalFullStarRetained R n K h then P.actualChartLinearReference p ⟨h,r⟩ else 0

theorem ActualOrientedLocalMesh.actualChartLinearReferenceOnOriginal_of_active
    {n : ℕ} {K : Q n→Prop} {Ψ : Coord→Coord} (P : ActualOrientedLocalMesh R n K Ψ)
    (p : Coord→EdgeMetric Coord) (h : {h : H n // OriginalFullStarRetained R n K h}) :
    P.actualChartLinearReferenceOnOriginal p h.1=P.actualChartLinearReference p h := by
  unfold ActualOrientedLocalMesh.actualChartLinearReferenceOnOriginal
  rw [dite_eq_left h.2]

theorem actual_partial_chart_exact_original_sample_cochain
    [∀ n,Fintype (H n)] (n : ℕ) (K : Q n→Prop) [Fintype {h : H n // OriginalFullStarRetained R n K h}]
    (Ψ : Coord→Coord) (P : ActualOrientedLocalMesh R n K Ψ) (p : Coord→EdgeMetric Coord)
    (z : ∀ n,H n→Ref 2) (sourceTest w : Coord→ℝ)
    (weight : ∀ h : {h : H n // OriginalFullStarRetained R n K h},w (Ψ (R.hingeSample z n h.1))=sourceTest (R.hingeSample z n h.1)) :
    (∑ h : H n,sourceTest (R.hingeSample z n h)*P.actualChartLinearReferenceOnOriginal p h)=
    ∑ h : {h : H n // OriginalFullStarRetained R n K h},
      2*P.activeChartDefect 1 p h*w (Ψ (R.hingeSample z n h.1))*(P.rechartedPlane h.1 h.2).triangle.properArea := by
  classical
  let V := {h : H n // OriginalFullStarRetained R n K h}
  let f := fun h : H n=>sourceTest (R.hingeSample z n h)*P.actualChartLinearReferenceOnOriginal p h
  let j : V↪H n := ⟨fun h=>h.1,fun _ _ e=>Subtype.ext e⟩
  have pick : (Finset.univ : Finset V).map j=Finset.univ.filter (OriginalFullStarRetained R n K) := by
    ext h
    rw [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨v,_,e⟩
      have q : v.1=h := e
      exact ⟨Finset.mem_univ _,q ▸ v.2⟩
    · rintro ⟨_,e⟩
      exact ⟨⟨h,e⟩,Finset.mem_univ _,rfl⟩
  have E : (∑ h : H n,f h)=∑ h : V,f h.1 := by
    rw [show (∑ h : V,f h.1)=∑ h∈(Finset.univ : Finset V).map j,f h from by rw [Finset.sum_map]; rfl,pick]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro h _ notMem
    have H : ¬OriginalFullStarRetained R n K h := fun H=>notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
    unfold f ActualOrientedLocalMesh.actualChartLinearReferenceOnOriginal
    rw [dite_eq_right H,mul_zero]
  change (∑ h : H n,f h)=_
  rw [E]
  apply Finset.sum_congr rfl
  intro h _
  unfold f
  rw [P.actualChartLinearReferenceOnOriginal_of_active,weight]
  unfold ActualOrientedLocalMesh.actualChartLinearReference
  ring

/-- All chart-local geometric/witness inputs are shown individually.
The counting measure and packing lie in the original mesh, whereas
its actual new tested weak flux is computed on the selected cells. -/
structure ActualPartialLinearChartData (R : PhysicalFiniteRefinement Q T E H)
    (K : ∀ n,Q n→Prop) (Ψ : Coord→Coord)
    (P : ∀ n,ActualOrientedLocalMesh R n (K n) Ψ) (p : Coord→EdgeMetric Coord)
    (w : Coord→ℝ) (sourceTest : Coord→ℝ) (z : ∀ n,H n→Ref 2) (a : ℕ→ℝ) where
  fallback : ∀ n,{q : Q n // K n q}
  disj : ∀ n,Pairwise (Disjoint on fun q=>interior ((P n).cellPath q 1).S.physicalSimplex)
  cover : ∀ n,tsupport w⊆⋃ q,((P n).cellPath q 1).S.physicalSimplex
  halo : ∀ n t i,originalRestrictedStarLabel R n (K n) t i=none→Disjoint (tsupport w)
    ((((P n).facePath 1 t).facet.triangleProperParam i).embed '' solid 2)
  exterior : ∀ n (e : (R.face n).RetainedExposed (K n)),Disjoint (tsupport w)
    ((((P n).cellPath (((P n).chartedFaceIncidences 1 ⟨zero_le_one,le_rfl⟩).occurrence (.inr e)).1 1).S.boundaryProperParam
      (((P n).chartedFaceIncidences 1 ⟨zero_le_one,le_rfl⟩).occurrence (.inr e)).2).embed '' solid 3)
  wSmooth : ContDiff ℝ 2 w
  compact : HasCompactSupport w
  pSmooth : ContDiff ℝ 2 p
  sym : ∀ x u v,p x u v=p x v u
  patch : Set Coord
  L : ℝ
  L0 : 0≤L
  lip : metricLipschitzOn p patch L
  b : ℕ→ℝ
  b0 : ∀ n,0≤b n
  bVanish : Tendsto b atTop (𝓝 0)
  Cshape : ℝ
  Cshape0 : 0≤Cshape
  cellBall : ∀ n q,let S := ((P n).cellPath q 1).S; closedBall S.base S.h⊆patch
  cellSize : ∀ n q,((P n).cellPath q 1).S.h≤b n
  cellShape : ∀ n q,‖(((P n).cellPath q 1).S.frame.symm : Coord→L[ℝ] Coord)‖≤Cshape
  U : Set Coord
  komp : IsCompact U
  scope : ∀ n,R.domain n⊆U
  C : ℝ
  C0 : 0≤C
  originalSize : ∀ n q,(R.cell n q).S.h≤a n
  originalShape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C
  Lt : ℝ
  Lt0 : 0≤Lt
  testLip : ∀ x y,|w x-w y|≤Lt*‖x-y‖
  B : ℝ
  B0 : 0≤B
  D : ℝ
  D0 : 0≤D
  E : ℝ
  E0 : 0≤E
  geom : ∀ n (h : {h : H n // OriginalFullStarRetained R n (K n) h}),
    ‖((P n).rechartedPlane h.1 h.2).triangle.tangent‖≤D*((R.registry n).localHingeScale h.1)
  sample : ∀ n (h : {h : H n // OriginalFullStarRetained R n (K n) h}),
    ‖((P n).rechartedPlane h.1 h.2).triangle.embed (z n h.1)-Ψ (R.hingeSample z n h.1)‖≤
      E*((R.registry n).localHingeScale h.1)
  defect : ∀ n (h : {h : H n // OriginalFullStarRetained R n (K n) h}),
    |(P n).activeChartDefect 1 p h|≤B*((R.registry n).localHingeScale h.1)^2
  sampleIn : ∀ n h,z n h∈solid 2
  weight : ∀ n (h : {h : H n // OriginalFullStarRetained R n (K n) h}),
    w (Ψ (R.hingeSample z n h.1))=sourceTest (R.hingeSample z n h.1)

theorem original_actual_partial_sampled_weak_limit
    [∀ n,Fintype (Q n)] [∀ n,DecidableEq (Q n)] [∀ n,Fintype (H n)] [∀ n,DecidableEq (H n)]
    (K : ∀ n,Q n→Prop) (Ψ : Coord→Coord)
    [∀ n,Fintype {q : Q n // K n q}] [∀ n,DecidableEq {q : Q n // K n q}]
    [∀ n,Fintype ((R.face n).RetainedPair (K n))] [∀ n,Fintype ((R.face n).RetainedExposed (K n))]
    [∀ n,Fintype {h : H n // OriginalFullStarRetained R n (K n) h}]
    (P : ∀ n,ActualOrientedLocalMesh R n (K n) Ψ) (p : Coord→EdgeMetric Coord)
    (w sourceTest : Coord→ℝ) (z : ∀ n,H n→Ref 2) (a : ℕ→ℝ)
    (nonnegative : ∀ n,0≤a n) (vanishes : Tendsto a atTop (𝓝 0))
    (C : ActualPartialLinearChartData R K Ψ P p w sourceTest z a) :
    Tendsto (fun n=>∑ h : H n,sourceTest (R.hingeSample z n h)*(P n).actualChartLinearReferenceOnOriginal p h)
      atTop (𝓝 (invariantVolumeFactor*(∫ x,classicalFlatScalar inverseBackground (fun y i j=>p y (axis i) (axis j)) x*w x))) := by
  let S := fun n=> ∑ h : H n,sourceTest (R.hingeSample z n h)*(P n).actualChartLinearReferenceOnOriginal p h
  let T := fun n=> ∑ h : {h : H n // OriginalFullStarRetained R n (K n) h},
    2*(P n).activeChartDefect 1 p h*(∫ x,w x ∂((P n).rechartedPlane h.1 h.2).triangle.measure)
  let d := fun n=>S n-T n
  have hW := original_actual_recharted_active_weak_limit (R:=R) K Ψ P C.fallback C.disj w C.wSmooth C.compact C.cover
    C.halo C.exterior p C.pSmooth C.sym C.patch C.L C.Cshape C.L0 C.Cshape0 C.lip C.b C.b0 C.bVanish C.cellBall C.cellSize C.cellShape
  change Tendsto T atTop _ at hW
  let c := actualQuadTrueSampleConst C.Lt C.B C.D C.E
  let M := physicalAdaptiveCountConstant C.C*(volume : Measure Coord).real C.U
  have hErr (n : ℕ) : |d n|≤c*(a n*M) := by
    have E := original_actual_partial_chart_quadrature_error (R:=R) n (K n) Ψ (P n) p w C.wSmooth.continuous z
      C.Lt C.C C.B C.D C.E (a n) C.Lt0 C.C0 C.B0 C.D0 C.E0 (nonnegative n) C.testLip
      (C.originalSize n) (C.originalShape n) C.U C.komp (C.scope n) (C.sampleIn n) (C.geom n) (C.sample n) (C.defect n)
    have S₀ := actual_partial_chart_exact_original_sample_cochain (R:=R) n (K n) Ψ (P n) p z sourceTest w (C.weight n)
    change S n=_ at S₀
    unfold d
    rw [S₀]
    exact E
  have hZ : Tendsto d atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    have C₁ : Tendsto (fun _ : ℕ=>c) atTop (𝓝 c) := tendsto_const_nhds
    have M₁ : Tendsto (fun _ : ℕ=>M) atTop (𝓝 M) := tendsto_const_nhds
    exact squeeze_zero (fun _=>abs_nonneg _) hErr (by simpa only [zero_mul,mul_zero] using C₁.mul (vanishes.mul M₁))
  change Tendsto S atTop _
  convert hZ.add hW using 1
  · funext n
    simp [d]
  · simp

#print axioms ActualOrientedLocalMesh.actualChartLinearReferenceOnOriginal_of_active
#print axioms actual_partial_chart_exact_original_sample_cochain
#print axioms original_actual_partial_sampled_weak_limit
end
end SAQG.Sections.Gravity.ReggeInterpolation
