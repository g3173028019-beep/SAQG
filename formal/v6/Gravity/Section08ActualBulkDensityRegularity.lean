import Gravity.Section08ActualBulkSpatialJets
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The actual Einstein scalar density is jointly C³ on the strict
Lorentz branch, with no external assumption on curvature jets.
Differentiation in a compactly supported integral follows from the
pinned Mathlib dominated parametric integral theorem. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 2350000

private theorem original_det_components_contDiffAt
    (G : HistorySpaceTime→Matrix4) (x : HistorySpaceTime)
    (reg : ∀ i j,ContDiffAt ℝ 3 (fun p=>G p i j) x) :
    ContDiffAt ℝ 3 (fun p=>(G p).det) x := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod (fun i _=>reg (σ i) i))

private theorem original_inverse_components_contDiffAt
    (G : HistorySpaceTime→Matrix4) (x : HistorySpaceTime)
    (reg : ∀ i j,ContDiffAt ℝ 3 (fun p=>G p i j) x)
    (det : (G x).det≠0) (i j : Fin 4) :
    ContDiffAt ℝ 3 (fun p=>coordinateMetricInverse (G p) i j) x := by
  have H := (original_det_components_contDiffAt G x reg).inv det
  have U (a b : Fin 4) : ContDiffAt ℝ 3 (fun p=>(G p).updateRow j (Pi.single i 1) a b) x := by
    by_cases e : a=j
    · subst a
      simpa only [Matrix.updateRow_self] using (contDiffAt_const (c:=((Pi.single i 1 : Fin 4→ℝ) b)) :
        ContDiffAt ℝ 3 _ x)
    · simpa only [Matrix.updateRow_ne e] using reg a b
  simp_rw [coordinateMetricInverse,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  exact H.mul (original_det_components_contDiffAt _ _ U)

theorem original_actual_curvature_density_joint_C3At
    (G : HistorySpaceTime→MetricComponents) (x : HistorySpaceTime)
    (reg : ∀ i j,ContDiff ℝ 5 (fun p=>G p i j))
    (det : Matrix.det (G x : Matrix4)<0) :
    ContDiffAt ℝ 3 (fun p : HistorySpaceTime=>
      actualSmoothCoordinateCurvatureDensity (fun y=>G (p.1,y)) p.2) x := by
  let Gm : HistorySpaceTime→Matrix4 := G
  let U := fun p=>coordinateMetricInverse (Gm p)
  let V := fun p=>coordinateVolumeDensity (Gm p)
  let P := fun p : HistorySpaceTime=>actualFirstSpatialMetricJet (fun y=>G (p.1,y)) p.2
  let Q := fun p : HistorySpaceTime=>actualSecondSpatialMetricJet (fun y=>G (p.1,y)) p.2
  have g (i j : Fin 4) : ContDiffAt ℝ 3 (fun p=>Gm p i j) x := ((reg i j).of_le (by norm_num)).contDiffAt
  have u (i j : Fin 4) : ContDiffAt ℝ 3 (fun p=>U p i j) x :=
    original_inverse_components_contDiffAt Gm x g det.ne i j
  have v : ContDiffAt ℝ 3 V x := (original_det_components_contDiffAt Gm x g).neg.sqrt (neg_pos.mpr det).ne'
  have p (a i j : Fin 4) : ContDiffAt ℝ 3 (fun q=>P q a i j) x :=
    ((actual_history_space_time_spatial_first_jet G a i j (reg i j)).of_le (by norm_num)).contDiffAt
  have q (a b i j : Fin 4) : ContDiffAt ℝ 3 (fun q=>Q q a b i j) x :=
    (actual_history_space_time_spatial_second_jet G a b i j (reg i j)).contDiffAt
  have low (l i j : Fin 4) : ContDiffAt ℝ 3 (fun y=>loweredFirstConnection (P y) l i j) x :=
    (((p i l j).add (p j l i)).sub (p l i j)).div_const 2
  have high (k i j : Fin 4) : ContDiffAt ℝ 3 (fun y=>raisedConnection (U y) (P y) k i j) x :=
    ContDiffAt.sum (fun l _=>(u k l).mul (low l i j))
  have low2 (d l i j : Fin 4) : ContDiffAt ℝ 3 (fun y=>loweredFirstConnection (Q y d) l i j) x :=
    (((q d i l j).add (q d j l i)).sub (q d l i j)).div_const 2
  have high2 (d k i j : Fin 4) : ContDiffAt ℝ 3 (fun y=>raisedConnection (U y) (Q y d) k i j) x :=
    ContDiffAt.sum (fun l _=>(u k l).mul (low2 d l i j))
  have iv (d k l : Fin 4) : ContDiffAt ℝ 3 (fun y=>inverseFirstVariation (U y) (P y) d k l) x :=
    (ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>((u k i).mul (p d i j)).mul (u j l)))).neg
  have qp (d k i j : Fin 4) : ContDiffAt ℝ 3 (fun y=>connectionQuadraticPart (U y) (P y) d k i j) x :=
    ContDiffAt.sum (fun l _=>(iv d k l).mul (low l i j))
  have lin (i j : Fin 4) : ContDiffAt ℝ 3 (fun y=>linearRicci (U y) (Q y) i j) x :=
    ContDiffAt.sum (fun k _=>(high2 k k i j).sub (high2 j k i k))
  have quad (i j : Fin 4) : ContDiffAt ℝ 3 (fun y=>quadraticRicci (U y) (P y) i j) x :=
    ContDiffAt.sum (fun k _=>
      ((qp k k i j).sub (qp j k i k)).add
        (ContDiffAt.sum (fun l _=>((high k k l).mul (high l i j)).sub ((high k j l).mul (high l i k)))))
  change ContDiffAt ℝ 3 (fun y=>smoothScalarDensity (V y) (U y) (P y) (Q y)) x
  exact ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>(v.mul (u i j)).mul ((lin i j).add (quad i j))))

#print axioms original_actual_curvature_density_joint_C3At
end
end SAQG.Sections.Gravity.ReggeInterpolation
