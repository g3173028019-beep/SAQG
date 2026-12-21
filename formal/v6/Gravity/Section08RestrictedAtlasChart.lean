import Gravity.Section08LocalChartSampling
import Gravity.Section08ActualAtlasLocalization
import Gravity.Section08EffectiveLocalPartition

/-! A chart carries its own genuine varying local incidence types.
Only actively tested original hinges have to appear, after taking a
star collar. Exact signed areas and defects are derived across that
correspondence, not fields that prescribe physical equality. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes GeodesicRescaled
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2350000

variable {Q T E H Q' T' E' H' : ℕ→Type}
variable {R : PhysicalFiniteRefinement Q T E H} {R' : PhysicalFiniteRefinement Q' T' E' H'}

def extendLocalHinge {H H' : Type} (ι : H'↪H) (a : H'→ℝ) (h : H) : ℝ := by
  classical
  exact if E : ∃ h',ι h'=h then a (Classical.choose E) else 0

theorem extendLocalHinge_apply {H H' : Type} (ι : H'↪H) (a : H'→ℝ) (h : H') :
    extendLocalHinge ι a (ι h)=a h := by
  unfold extendLocalHinge
  split
  · rename_i W
    rw [ι.injective (Classical.choose_spec W)]
  · rename_i W
    exact (W ⟨h,rfl⟩).elim

theorem actual_local_hinge_sum_reindex {H H' : Type} [Fintype H] [Fintype H']
    (ι : H'↪H) (w : H→ℝ) (a : H'→ℝ) :
    (∑ h : H,w h*extendLocalHinge ι a h)=∑ h : H',w (ι h)*a h := by
  classical
  have G : (∑ h ∈ Finset.univ.map ι,w h*extendLocalHinge ι a h)=
      (∑ h : H,w h*extendLocalHinge ι a h) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro h _ hn
    have H : ¬∃ h',ι h'=h := by
      rintro ⟨h',rfl⟩
      exact hn (Finset.mem_map.mpr ⟨h',Finset.mem_univ _,rfl⟩)
    simp [extendLocalHinge,H]
  rw [←G,Finset.sum_map]
  simp only [extendLocalHinge_apply]

structure RestrictedNormalAtlasChart
    (G : PhysicalGeodesicHistory R) (G' : PhysicalGeodesicHistory R')
    (t : ℝ) (z : ∀ n,H n→Ref 2) (r δ Cvol Jb Lbound : ℝ) (S : ℕ)
    (Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ) where
  D : ActualDensityPartitionChart (historyCoordinateComponents G t) Cvol r Jb
  exactMetric : D.g'=historyCoordinateComponents G' t
  ι : ∀ n,H' n↪H n
  cover : ∀ n h,D.sourceTest (R.hingeSample z n h)≠0→∃ h',ι n h'=h
  weight : ∀ n h',D.w (D.Ψ (R.hingeSample z n (ι n h')))=D.sourceTest (R.hingeSample z n (ι n h'))
  chart : LocalPhysicalChartControl G G' D.Ψ D.A t
  reg : ∀ n h',LocalPhysicalChartedHingeRegistry R R' n (ι n h') h' D.Ψ
  vertex : ∀ n h' i j,(R'.cell n (R'.incidentCell n h' ((reg n h').mapIndex i))).S.vertex j=
    D.Ψ ((R.cell n (R.incidentCell n (ι n h') i)).S.vertex j)
  Lsize : ℝ
  Bsize : ℝ
  hLs : 0≤Lsize
  hBs : 0≤Bsize
  speed : ∀ n h' o i j,SamePhysicalChartEdgeSize (G.edge n (R.incidentCell n (ι n h') o) i j)
    (G'.edge n (R'.incidentCell n h' ((reg n h').mapIndex o)) i j) D.Ψ D.A t Lsize Bsize
  orient : ∀ n h' i,G'.pos n h' ((reg n h').mapIndex i)=G.pos n (ι n h') i
  strict : ∀ n h' i,(actualHingePlane R n (ι n h')).edgeTangentDet (actualHingeIncidence R n (ι n h') i).after
    (G.squaredEdges n (R.incidentCell n (ι n h') i) t)≠0
  chartFactor : ∀ n h',(reg n h').B≤Lbound
  shape : UniformCausalShape R'
  patch : Set Coord
  C : ℝ
  L : ℝ
  M : ℝ
  N : ℝ
  κ : ℝ
  A : ℝ
  W : ℝ
  hC : 0≤C
  hL : 0≤L
  hM : 0≤M
  hN : 0≤N
  hκ : 0≤κ
  hA : 0≤A
  hW : 0≤W
  test : PhysicalRefinementTest R' patch D.w C
  hSmooth : ContDiff ℝ 2 (historyChartStrain G' t)
  lip : metricLipschitzOn (historyChartStrain G' t) patch L
  wSmooth : ContDiff ℝ 2 D.w
  wSupport : HasCompactSupport D.w
  chartGeom : PhysicalAdaptiveTaylorScope R' (historyChartStrain G' t) (fun n h'=>z n (ι n h')) M N κ
  sample : ∀ n h',z n (ι n h')∈solid 2
  chartLip : ∀ n h' i,let P := (actualHingePlane R n (ι n h')).triangle
    ‖D.Ψ (P.vertex i)-D.Ψ (P.embed (z n (ι n h')))‖≤A*‖P.vertex i-P.embed (z n (ι n h'))‖
  wLip : ∀ x y,|D.w x-D.w y|≤W*‖x-y‖
  U' : Set Coord
  compactU' : IsCompact U'
  chartScope : ∀ n,R'.domain n⊆U'
  star : ∀ n h',((R'.registry n).walk h').length≤S
  primitive : ∀ n h' i, let D' := R'.registry n; let X := D'.indexedIncidence h'
    actualCircuitWedgeGramMap X (finRotate _) (D'.localHingeScale h') i (R'.taylorFlatLengths n h')
      ∈compactWedgeClass Cg μ
  coeff : ∀ n h' i k l, let D' := R'.registry n; let X := D'.indexedIncidence h'
    let a := D'.localHingeScale h'; let P := physicalAnchor D'.A (D'.ref h')
    ‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray
      (X (finRotate _ i)).ray k) l‖≤Ab
  local_size : ∀ᶠ n in atTop,
    PhysicalCircuitSizeInputs G' (fun n h'=>z n (ι n h')) n t r δ Step RefB Rem Geo AreaB AreaDelta LinB
  frozen_branch : ∀ᶠ n in atTop,∀ h',
    PhysicalFrozenTaylorAdmissible G' n h' t (R'.hingeSample (fun n h'=>z n (ι n h')) n h') ∧
    (frozenCovectorMatrix (G'.g (t,R'.hingeSample (fun n h'=>z n (ι n h')) n h'))).det≠0

variable {G : PhysicalGeodesicHistory R} {G' : PhysicalGeodesicHistory R'}
variable {t : ℝ} {z : ∀ n,H n→Ref 2} {r δ Cvol Jb Lbound : ℝ} {S : ℕ}
variable {Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB : ℝ}

theorem RestrictedNormalAtlasChart.actual_local_history_C1
    (P : RestrictedNormalAtlasChart G G' t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB) :
    Differentiable ℝ (fun x=>G'.g (t,x)) := by
  have G : (fun x=>G'.g (t,x))=fun x=>historyChartStrain G' t x+flatPairContinuous := by
    funext x
    unfold historyChartStrain
    abel
  rw [G]
  exact (P.hSmooth.differentiable (by norm_num)).add (differentiable_const flatPairContinuous)

theorem RestrictedNormalAtlasChart.actual_local_taylor_inputs
    (P : RestrictedNormalAtlasChart G G' t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB) :
    ∀ᶠ n in atTop,PhysicalCircuitTaylorInputs G' (fun n h'=>z n (P.ι n h')) n t r δ Step RefB Rem Geo AreaB AreaDelta LinB := by
  have hD := P.actual_local_history_C1
  filter_upwards [P.local_size,P.frozen_branch] with n B D
  refine ⟨fun h=>G'.taylorFrozen_defect_zero n h t _ (D h).1,B.fit,B.frozen_near,B.length_inc,
    B.metric_tail,B.path_error,fun h=>G'.taylorCircuit_affine_zero_at_flat n h t _ (hD _),
    fun h=>G'.taylorCircuit_affine_zero_at_actual_frozen n h t _ (hD _) (D h).2 (D h).1,?_,
    B.area_bound,B.area_delta,B.linear_bound⟩
  intro h
  let Z := actualHingePlane R' n h
  let x := Z.triangle.tangent (refAxis 0)
  let y := Z.triangle.tangent (refAxis 1)
  have A : Z.triangle.gram.det=flatPair x x*flatPair y y-(flatPair x y)^2 := by
    rw [Matrix.det_fin_two]
    simp only [ProperParam.gram_apply,←flatPair_apply,x,y]
    rw [flatPair_comm (Z.triangle.tangent (refAxis 1)) (Z.triangle.tangent (refAxis 0)),pow_two]
  change flatPair x x*flatPair y y-(flatPair x y)^2≠0
  rw [←A]
  exact ((R'.registry n).anchorTriangle_gram_pos h).ne'

theorem RestrictedNormalAtlasChart.actual_local_source_hinge_density
    (P : RestrictedNormalAtlasChart G G' t z r δ Cvol Jb Lbound S Cg μ Ab Step RefB Rem Geo AreaB AreaDelta LinB)
    (n : ℕ) (h' : H' n) :
    actualHingeCurvatureDensity G' t n h'=actualHingeCurvatureDensity G t n (P.ι n h') := by
  have E := G.actual_local_recharted_hingeArea_and_defect G' n (P.ι n h') h' t P.D.Ψ P.D.A
    P.chart (P.reg n h') (P.vertex n h') P.Lsize P.Bsize P.hLs P.hBs
    (P.speed n h') (P.orient n h') (P.strict n h')
  unfold actualHingeCurvatureDensity
  rw [E.1,E.2]

#print axioms extendLocalHinge_apply
#print axioms actual_local_hinge_sum_reindex
#print axioms RestrictedNormalAtlasChart.actual_local_taylor_inputs
#print axioms RestrictedNormalAtlasChart.actual_local_source_hinge_density
end
end SAQG.Sections.Gravity.ReggeInterpolation
