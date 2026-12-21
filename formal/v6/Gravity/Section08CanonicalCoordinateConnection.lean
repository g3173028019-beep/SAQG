import Gravity.Section08ActualDensityRechart

/-! The physical/geodesic Koszul connection and manuscript's computed
raised-coordinate connection agree in every real metric chart. We
recover the exact components, then verify differentiability directly
from the metric's two derivatives and the real cofactor inverse. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Matrix AffineStar GeodesicBVP GeodesicEdge
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

private theorem clmSum_eval {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {ι : Type} (s : Finset ι)
    (f : ι→A→L[ℝ]B) (a : A) : (∑ i∈s,f i) a=∑ i∈s,f i a :=
  map_sum (ContinuousLinearMap.apply ℝ B a).toLinearMap f s

private theorem clmSmul_eval {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (r : ℝ) (f : A→L[ℝ]B) (a : A) :
    (r • f) a=r • f a := rfl

def edgeMetricComponents (G : Coord→EdgeMetric Coord) : ComponentField :=
  fun x i j=>G x (axis i) (axis j)

theorem coordinateEdgeMetric_exact_reconstruct (G : Coord→EdgeMetric Coord) :
    (fun y=>coordinateEdgeMetric (edgeMetricComponents G y))=G := by
  funext y
  ext v w
  refine (coordinateEdgeMetric_apply (edgeMetricComponents G y) v w).trans ?_
  conv_rhs => rw [←coord_axis_sum v,←coord_axis_sum w]
  simp only [map_sum,map_smul,clmSum_eval,clmSmul_eval,smul_eq_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  unfold edgeMetricComponents
  ring

private def nativeMetricEval (v w : Coord) : EdgeMetric Coord→L[ℝ]ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (Coord→L[ℝ]ℝ) v)

theorem native_metric_component_derivative (G : Coord→EdgeMetric Coord) (x : Coord)
    (D : DifferentiableAt ℝ G x) (a i j : Fin 4) :
    actualFirstSpatialMetricJet (edgeMetricComponents G) x a i j=
      fderiv ℝ G x (axis a) (axis i) (axis j) := by
  let L := nativeMetricEval (axis i) (axis j)
  have H := (L.hasFDerivAt.comp x D.hasFDerivAt).fderiv
  exact congrArg (fun T : Coord→L[ℝ]ℝ=>T (axis a)) H

private theorem native_metric_dual_on_axis (G : Coord→EdgeMetric Coord) (x : Coord)
    (S : ∀ v w,G x v w=G x w v) (v : Coord) (a : Fin 4) :
    G x v (axis a)=∑ k,edgeMetricComponents G x a k*v k := by
  rw [S]
  conv_lhs => rw [←coord_axis_sum v]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  unfold edgeMetricComponents
  ring

theorem coordinateRaisedField_eq_nativeKoszul (G : Coord→EdgeMetric Coord)
    (Γ : Coord→Connection Coord) (x : Coord)
    (D : DifferentiableAt ℝ G x) (S : ∀ y v w,G y v w=G y w v)
    (det : (asCoordinateMatrix (edgeMetricComponents G) x).det≠0)
    (K : MetricKoszulAt G Γ x) :
    coordinateRaisedField (edgeMetricComponents G) x=Γ x := by
  let g := edgeMetricComponents G
  let M : Matrix4 := g x
  let P := actualFirstSpatialMetricJet g x
  have A (i j : Fin 4) : Γ x (axis i) (axis j)=M⁻¹ *ᵥ (fun l=>loweredFirstConnection P l i j) := by
    let v := Γ x (axis i) (axis j)
    have Z : M *ᵥ v=(fun l=>loweredFirstConnection P l i j) := by
      funext l
      have J := K (axis i) (axis j) (axis l)
      rw [native_metric_dual_on_axis G x (S x)] at J
      change (∑ k,g x l k*v k)=(P i l j+P j l i-P l i j)/2
      have F (a i j : Fin 4) : P a i j=fderiv ℝ G x (axis a) (axis i) (axis j) :=
        native_metric_component_derivative G x D a i j
      have SP (a i j : Fin 4) : P a i j=P a j i := by
        unfold P actualFirstSpatialMetricJet
        rw [show (fun y=>g y i j)=(fun y=>g y j i) from funext (fun y=>S y _ _)]
      rw [SP i l j,SP j l i,F,F,F]
      linarith only [J]
    have E := congrArg (fun w=>M⁻¹ *ᵥ w) Z
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),one_mulVec] at E
    exact E
  have q (i j : Fin 4) : coordinateRaisedField g x (axis i) (axis j)=Γ x (axis i) (axis j) := by
    funext k
    rw [coordinateRaisedField_basis,A]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change coordinateRaisedField g x v w=Γ x v w
  rw [←coord_axis_sum v,←coord_axis_sum w]
  simp only [map_sum,map_smul,clmSum_eval,clmSmul_eval,q]

theorem canonical_coordinateRaisedField_differentiable
    (g : ComponentField) (x : Coord)
    (C : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (det : (asCoordinateMatrix g x).det≠0) :
    DifferentiableAt ℝ (coordinateRaisedField g) x := by
  have A (a i j : Fin 4) : DifferentiableAt ℝ (fun y=>actualFirstSpatialMetricJet g y a i j) x := by
    let E := ContinuousLinearMap.apply ℝ ℝ (axis a)
    have h : ContDiffAt ℝ 1 (fderiv ℝ (fun y=>g y i j)) x := (C i j).fderiv_right (by norm_num)
    exact E.differentiableAt.comp x (h.differentiableAt (by decide))
  have B (k l : Fin 4) : DifferentiableAt ℝ (fun y=>coordinateMetricInverse (g y) k l) x :=
    real_coordinate_inverse_diff g x (fun i j=>(C i j).differentiableAt (by decide)) det k l
  have L (l i j : Fin 4) : DifferentiableAt ℝ (fun y=>loweredFirstConnection
      (actualFirstSpatialMetricJet g y) l i j) x := by
    change DifferentiableAt ℝ (fun y=>(actualFirstSpatialMetricJet g y i l j+
      actualFirstSpatialMetricJet g y j l i-actualFirstSpatialMetricJet g y l i j)/2) x
    have E : (fun y=>(actualFirstSpatialMetricJet g y i l j+
      actualFirstSpatialMetricJet g y j l i-actualFirstSpatialMetricJet g y l i j)/2)=
        (fun y=>(1/2:ℝ)*(actualFirstSpatialMetricJet g y i l j+
          actualFirstSpatialMetricJet g y j l i-actualFirstSpatialMetricJet g y l i j)) := by
      funext y; ring
    rw [E]
    exact (((A i l j).fun_add (A j l i)).fun_sub (A l i j)).const_mul (1/2:ℝ)
  have F (k i j : Fin 4) : DifferentiableAt ℝ (fun y=>raisedConnection
      (coordinateMetricInverse (g y)) (actualFirstSpatialMetricJet g y) k i j) x :=
    DifferentiableAt.fun_sum (fun l _=>(B k l).mul (L l i j))
  have f (k i j : Fin 4) :
      (fun y=>(coordDual i).smulRight ((coordDual j).smulRight
        (raisedConnection (coordinateMetricInverse (g y)) (actualFirstSpatialMetricJet g y) k i j • axis k))) =
      (fun y=>raisedConnection (coordinateMetricInverse (g y)) (actualFirstSpatialMetricJet g y) k i j •
        (coordDual i).smulRight ((coordDual j).smulRight (axis k))) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.smulRight_apply,clmSmul_eval,smul_smul]
    congr 1
    ring
  unfold coordinateRaisedField
  apply DifferentiableAt.fun_sum
  intro k _
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  rw [f]
  let C : Connection Coord := (coordDual i).smulRight ((coordDual j).smulRight (axis k))
  let L : ℝ→L[ℝ]Connection Coord := (ContinuousLinearMap.id ℝ ℝ).smulRight C
  exact L.differentiableAt.comp x (F k i j)

#print axioms coordinateEdgeMetric_exact_reconstruct
#print axioms coordinateRaisedField_eq_nativeKoszul
#print axioms canonical_coordinateRaisedField_differentiable
end
end SAQG.Sections.Gravity.ReggeInterpolation
