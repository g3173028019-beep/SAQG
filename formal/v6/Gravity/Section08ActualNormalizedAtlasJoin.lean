import Gravity.Section08ActualRegisteredNormalizedFinitePartition
import Gravity.Section08ActualUniformDensityRegistry
import Gravity.Section08ActualPartialAtlasEventually

/-! Join the actual normalized geometric comparison to the canonical
coordinate density of the same physical history. Original scalar,
normalized inverse, target scalar, and target metric are identified
literally before instantiating the eventual weak/variation endpoint. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric MeasureTheory AffineStar SimplexStokes
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 730

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

structure ActualRegisteredLocalComparison (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2)
    (a : ℕ→ℝ) (r δ b : ℝ) (B : ActualPartialPhysicalConstants)
    (c : Coord) (Ξ : Coord→Coord) (g : Coord→EdgeMetric Coord) (u w : Coord→ℝ) where
  mesh : ∀ n,ActualOrientedLocalMesh R n (originalCellInCollar R n c (r/8)) Ξ
  start : ℕ
  linear : ActualPartialLinearChartData (R.actualTail start)
    (fun n=>originalCellInCollar R (n+start) c (r/8)) Ξ
    (fun n=>(mesh (n+start)).actualTail R start n) (fun y=>g y-flatPairContinuous) w u
    (fun n=>z (n+start)) (fun n=>a (n+start))
  active : ∀ᶠ n in atTop,∀ h,u (R.hingeSample z n h)≠0→
    OriginalFullStarRetained R n (originalCellInCollar R n c (r/8)) h
  physical : ∀ᶠ n in atTop,∀ h : {h : H n // OriginalFullStarRetained R n (originalCellInCollar R n c (r/8)) h},
    u (R.hingeSample z n h.1)≠0→
    Nonempty (ActualPartialStarPhysicalData (mesh n) G t h g (Ξ (R.hingeSample z n h.1))
      (b*(R.registry n).localHingeScale h.1) r δ B)

theorem ActualRegisteredLocalComparison.toActualDensityChart
    {G : PhysicalGeodesicHistory R} {t : ℝ} {z : ∀ n,H n→Ref 2} {a : ℕ→ℝ}
    {r δ b : ℝ} {B : ActualPartialPhysicalConstants}
    {c : Coord} {Ξ : Coord→Coord} {g : Coord→EdgeMetric Coord} {u w : Coord→ℝ}
    (X : ActualRegisteredLocalComparison G t z a r δ b B c Ξ g u w)
    (Cvol Jb : ℝ) (A : ActualDensityPartitionChart (historyCoordinateComponents G t) Cvol r Jb)
    (metric : A.g'=fun x i j=>g x (axis i) (axis j)) (smooth : Continuous g)
    (coord : Ξ=A.Ψ) (test : w=A.w) (source : u=A.sourceTest) :
    ∃ D : ActualPartialEventualAtlasChart G t z a r δ Cvol Jb b B,D.density=A := by
  subst Ξ
  subst w
  subst u
  exact ⟨⟨A,g,metric,smooth,fun n=>originalCellInCollar R n c (r/8),X.mesh,X.start,X.linear,
    fun n h=>b*(R.registry n).localHingeScale h,fun _ _=>le_rfl,X.active,X.physical⟩,rfl⟩

theorem original_registered_normalized_comparisons_create_eventual_atlas
    (G : PhysicalGeodesicHistory R) (t : ℝ) (z : ∀ n,H n→Ref 2) (φ : Coord→ℝ) (a : ℕ→ℝ)
    (M : Set NormalChartParameters) (hM : IsCompact M)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ)
    (m : ℝ) (hm : 0<m) (low : ∀ v,(2*m)*‖v‖≤‖flatPairContinuous v‖)
    (Mscope : ∀ x∈tsupport φ,(t,x)∈M) :
    ∃ Cvol≥0,∃ r₀>0,∀ D≥0,∀ r>0,r≤r₀→∀ τ δ b : ℝ,∀ B : ActualPartialPhysicalConstants,
      ∀ P : ActualRegisteredNormalizedFinitePartition G t φ m D r τ,
      (∀ j,Nonempty (ActualRegisteredLocalComparison G t z a r δ b B (P.center j) (P.localField j).Ξ
        (G.normalizedMasterMetric t (P.center j) (P.J j)) (fun x=>P.weight j x*φ x) (P.w j)))→
      Nonempty (ActualPartialEventualRadiusWitness G t z φ a r δ Cvol 1536 b B) := by
  classical
  obtain ⟨Cvol,C0,r₀,r0,build⟩ := G.original_actual_uniform_density_registry M hM hg hΓ
  refine ⟨Cvol,C0,r₀,r0,?_⟩
  intro D D0 r rp hrr τ δ b B P compared
  let instI : Fintype P.I := P.finiteI
  have per (j : P.I) :
      ∃ A : ActualPartialEventualAtlasChart G t z a r δ Cvol 1536 b B,
        A.density.sourceTest=(fun x=>P.weight j x*φ x) := by
    let v := fun x=>P.weight j x*φ x
    let g := G.normalizedMasterMetric t (P.center j) (P.J j)
    obtain ⟨dens,eqg,eqΨ,_,eqw,eqs⟩ := build t (P.center j) (Mscope _ (P.physical j))
      (P.J j) (P.inverseBound j) (P.frame j) m D r τ hm D0 rp hrr low (P.small j) (P.localField j)
      v (P.sourceSmooth j) (P.sourceCompact j) ((P.localization j).trans (ball_subset_ball (by linarith only [rp])))
    obtain ⟨X⟩ := compared j
    have eg : dens.g'=fun y i k=>g y (axis i) (axis k) := eqg
    have tw : P.w j=dens.w := (P.literalWeight j).trans eqw.symm
    obtain ⟨A,AX⟩ := X.toActualDensityChart Cvol 1536 dens eg (P.localField j).metricSmooth.continuous
      eqΨ.symm tw eqs.symm
    exact ⟨A,by rw [AX]; exact eqs⟩
  choose charts agreement using per
  refine ⟨⟨P.I,P.finiteI,charts,P.weight,P.nonnegative,fun x hx=>P.partition x (subset_tsupport φ hx),?_⟩⟩
  intro j x
  exact congrFun (agreement j) x

#print axioms ActualRegisteredLocalComparison.toActualDensityChart
#print axioms original_registered_normalized_comparisons_create_eventual_atlas
end
end SAQG.Sections.Gravity.ReggeInterpolation
