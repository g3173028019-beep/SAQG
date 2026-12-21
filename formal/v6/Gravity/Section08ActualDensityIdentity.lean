import Gravity.Section08ActualCoordinateJets
import Gravity.Section08ActualRicciTrace

/-! The manuscript's smooth scalar-density formula is the inverse
contraction of the true Ricci trace. In particular, the differentiated
inverse term is the one already present in the original formula. -/
open Filter Matrix
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicBVP GeodesicEdge
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000

private theorem actualFirstComponent_diff (g : ComponentField) (x : Coord)
    (h : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x) (d i j : Fin 4) :
    DifferentiableAt ℝ (fun y=>actualFirstSpatialMetricJet g y d i j) x := by
  let L := ContinuousLinearMap.apply ℝ ℝ (axis d)
  have H : ContDiffAt ℝ 1 (fderiv ℝ (fun y=>g y i j)) x := (h i j).fderiv_right (by norm_num)
  exact L.differentiableAt.comp x (H.differentiableAt (by decide))

private theorem actualLoweredConnection_diff (g : ComponentField) (x : Coord)
    (h : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x) (l i j : Fin 4) :
    DifferentiableAt ℝ (fun y=>loweredFirstConnection (actualFirstSpatialMetricJet g y) l i j) x := by
  let f := fun y=>actualFirstSpatialMetricJet g y i l j
  let q := fun y=>actualFirstSpatialMetricJet g y j l i
  let r := fun y=>actualFirstSpatialMetricJet g y l i j
  have H : DifferentiableAt ℝ ((1/2:ℝ) • (f+q-r)) x :=
    (((actualFirstComponent_diff g x h i l j).add
      (actualFirstComponent_diff g x h j l i)).sub
      (actualFirstComponent_diff g x h l i j)).const_smul _
  convert H using 1
  funext z
  change (f z+q z-r z)/2=(1/2)*(f z+q z-r z)
  ring

private theorem actualLoweredConnection_jet (g : ComponentField) (x : Coord)
    (h : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x) (d l i j : Fin 4) :
    derivativeIn (axis d) (fun y=>loweredFirstConnection (actualFirstSpatialMetricJet g y) l i j) x=
      loweredFirstConnection (actualSecondSpatialMetricJet g x d) l i j := by
  let f := fun y=>actualFirstSpatialMetricJet g y i l j
  let q := fun y=>actualFirstSpatialMetricJet g y j l i
  let r := fun y=>actualFirstSpatialMetricJet g y l i j
  have F : HasFDerivAt f (fderiv ℝ f x) x := (actualFirstComponent_diff g x h i l j).hasFDerivAt
  have Q : HasFDerivAt q (fderiv ℝ q x) x := (actualFirstComponent_diff g x h j l i).hasFDerivAt
  have R : HasFDerivAt r (fderiv ℝ r x) x := (actualFirstComponent_diff g x h l i j).hasFDerivAt
  have E : (fun y=>loweredFirstConnection (actualFirstSpatialMetricJet g y) l i j)=
      (1/2:ℝ) • (f+q-r) := by
    funext z
    change (f z+q z-r z)/2=(1/2)*(f z+q z-r z)
    ring
  unfold derivativeIn
  rw [E,(((F.add Q).sub R).const_smul (1/2:ℝ)).fderiv]
  change (1/2)*(fderiv ℝ f x (axis d)+fderiv ℝ q x (axis d)-fderiv ℝ r x (axis d))=
    (fderiv ℝ f x (axis d)+fderiv ℝ q x (axis d)-fderiv ℝ r x (axis d))/2
  ring

theorem actual_raised_connection_metric_second_jet
    (g : ComponentField) (x : Coord)
    (h : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (detN : ∀ᶠ y in 𝓝 x,Matrix.det (asCoordinateMatrix g y)≠0)
    (d k i j : Fin 4) :
    let U := coordinateMetricInverse (g x)
    let P := actualFirstSpatialMetricJet g x
    let S := actualSecondSpatialMetricJet g x
    derivativeIn (axis d) (fun y=>raisedConnection (coordinateMetricInverse (g y))
      (actualFirstSpatialMetricJet g y) k i j) x=
      raisedConnection U (S d) k i j+connectionQuadraticPart U P d k i j := by
  let U := coordinateMetricInverse (g x)
  let P := actualFirstSpatialMetricJet g x
  let S := actualSecondSpatialMetricJet g x
  have hg (i j : Fin 4) := (h i j).differentiableAt (by decide)
  have hI (l : Fin 4) := real_coordinate_inverse_diff g x hg detN.self_of_nhds k l
  have hL (l : Fin 4) := actualLoweredConnection_diff g x h l i j
  have J (l : Fin 4) : derivativeIn (axis d) (fun y=>coordinateMetricInverse (g y) k l) x=
      inverseFirstVariation U P d k l := by
    have L := congrFun (congrFun (actual_coordinate_inverse_first_jet g x (axis d) hg detN) k) l
    change _ = -((U * (show Matrix4 from P d) * U) k l) at L
    rw [L]
    change -((U * (show Matrix4 from P d) * U) k l)=_
    unfold inverseFirstVariation
    have M : ∀ j, (U * (show Matrix4 from P d)) k j=∑ i,U k i*P d i j := fun _=>rfl
    rw [Matrix.mul_apply]
    simp_rw [M,Finset.sum_mul]
    rw [Finset.sum_comm]
  change derivativeIn (axis d) (fun y=>∑ l,coordinateMetricInverse (g y) k l*
       loweredFirstConnection (actualFirstSpatialMetricJet g y) l i j) x=_
  have T := coordinateJet_sum (fun l y=>coordinateMetricInverse (g y) k l*
    loweredFirstConnection (actualFirstSpatialMetricJet g y) l i j) x (axis d)
    (fun l=>(hI l).mul (hL l))
  refine T.trans ?_
  have EE (l : Fin 4) := (coordinateJet_product
    (fun y=>coordinateMetricInverse (g y) k l)
    (fun y=>loweredFirstConnection (actualFirstSpatialMetricJet g y) l i j) x (axis d)
    (hI l) (hL l))
  simp_rw [EE,actualLoweredConnection_jet g x h,J]
  exact Finset.sum_add_distrib

private def coordinateConnectionEval (k i j : Fin 4) : Connection Coord→L[ℝ]ℝ :=
  (coordDual k).comp ((ContinuousLinearMap.apply ℝ Coord (axis j)).comp
    (ContinuousLinearMap.apply ℝ (Coord→L[ℝ]Coord) (axis i)))

theorem actual_raised_coordinate_connection_derivative (g : ComponentField) (x : Coord)
    (h : DifferentiableAt ℝ (coordinateRaisedField g) x) (d k i j : Fin 4) :
    (fderiv ℝ (coordinateRaisedField g) x (axis d) (axis i) (axis j)) k=
      derivativeIn (axis d) (fun y=>raisedConnection (coordinateMetricInverse (g y))
           (actualFirstSpatialMetricJet g y) k i j) x := by
  let L := coordinateConnectionEval k i j
  have E : L ∘ coordinateRaisedField g=(fun y=>raisedConnection (coordinateMetricInverse (g y))
           (actualFirstSpatialMetricJet g y) k i j) :=
    funext (fun y=>coordinateRaisedField_basis g y k i j)
  have J := (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  rw [E] at J
  exact (congrArg (fun T : Coord→L[ℝ]ℝ=>T (axis d)) J).symm

theorem actual_Ricci_trace_coordinate_sum (Γ : Coord→Connection Coord) (x a b : Coord) :
    actualTraceRicci Γ x b a=∑ k,coordinateRiemann Γ x (axis k) b a k := by
  let F := actualRiemannTraceEndo Γ x b a
  let M : Matrix4 := fun i j=>coordinateRiemann Γ x (axis j) b a i
  have E : F=M.mulVecLin := by
    apply LinearMap.ext
    intro v
    funext i
    conv_lhs => rw [←coord_axis_sum v]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    change v j*coordinateRiemann Γ x (axis j) b a i=
      coordinateRiemann Γ x (axis j) b a i*v j
    ring
  change LinearMap.trace ℝ Coord F=_
  rw [E,Matrix.trace_mulVecLin_eq]
  rfl

private theorem coordinateConnection_one_axis (g : ComponentField) (x v : Coord)
    (k i : Fin 4) :
    coordinateRaisedField g x (axis i) v k=∑ l,
      raisedConnection (coordinateMetricInverse (g x)) (actualFirstSpatialMetricJet g x) k i l*v l := by
  rw [coordinateRaisedField_apply]
  rw [Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ E
    simp [axis,Ne.symm E]
  · simp

private theorem coordinateRaisedCoeff_symm (g : ComponentField) (x : Coord)
    (hs : ∀ y i j,g y i j=g y j i) (k i j : Fin 4) :
    raisedConnection (coordinateMetricInverse (g x)) (actualFirstSpatialMetricJet g x) k i j=
      raisedConnection (coordinateMetricInverse (g x)) (actualFirstSpatialMetricJet g x) k j i := by
  have E : (fun y=>g y i j)=(fun y=>g y j i) := funext (fun y=>hs y i j)
  unfold raisedConnection
  apply Finset.sum_congr rfl
  intro l _
  unfold loweredFirstConnection actualFirstSpatialMetricJet
  rw [E]
  ring

theorem original_actual_Ricci_trace_is_manuscript_contraction
    (g : ComponentField) (x : Coord)
    (h : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (hs : ∀ y i j,g y i j=g y j i)
    (detN : ∀ᶠ y in 𝓝 x,Matrix.det (asCoordinateMatrix g y)≠0)
    (dΓ : DifferentiableAt ℝ (coordinateRaisedField g) x)
    (i j : Fin 4) :
    actualTraceRicci (coordinateRaisedField g) x (axis j) (axis i)=
      linearRicci (coordinateMetricInverse (g x)) (actualSecondSpatialMetricJet g x) i j+
      quadraticRicci (coordinateMetricInverse (g x)) (actualFirstSpatialMetricJet g x) i j := by
  let Γ := coordinateRaisedField g
  let U : MetricComponents := coordinateMetricInverse (g x)
  let P := actualFirstSpatialMetricJet g x
  let S := actualSecondSpatialMetricJet g x
  have D (d k i j : Fin 4) :
      (fderiv ℝ Γ x (axis d) (axis i) (axis j)) k=
        raisedConnection U (S d) k i j+connectionQuadraticPart U P d k i j :=
    (actual_raised_coordinate_connection_derivative g x dΓ d k i j).trans
      (actual_raised_connection_metric_second_jet g x h detN d k i j)
  have dG (d k i j : Fin 4) : fderiv ℝ Γ x (axis d) (axis i) (axis j) k=
      fderiv ℝ Γ x (axis d) (axis j) (axis i) k := by
    rw [actual_raised_coordinate_connection_derivative g x dΓ,
      actual_raised_coordinate_connection_derivative g x dΓ]
    have A : (fun y=>raisedConnection (coordinateMetricInverse (g y)) (actualFirstSpatialMetricJet g y) k i j)=
      (fun y=>raisedConnection (coordinateMetricInverse (g y)) (actualFirstSpatialMetricJet g y) k j i) :=
      funext (fun y=>coordinateRaisedCoeff_symm g y hs k i j)
    rw [A]
  rw [actual_Ricci_trace_coordinate_sum]
  simp only [coordinateRiemann,Pi.add_apply,Pi.sub_apply]
  change _ = linearRicci U S i j+quadraticRicci U P i j
  unfold linearRicci quadraticRicci
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [dG k k j i,dG j k k i,D,D,
    coordinateConnection_one_axis,coordinateConnection_one_axis]
  simp_rw [coordinateRaisedField_basis]
  simp_rw [coordinateRaisedCoeff_symm g x hs _ j i,coordinateRaisedCoeff_symm g x hs _ k i]
  simp only [Finset.sum_sub_distrib]
  ring

theorem original_actual_density_equals_ricci_trace_contraction
    (g : ComponentField) (x : Coord)
    (h : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x)
    (hs : ∀ y i j,g y i j=g y j i)
    (detN : ∀ᶠ y in 𝓝 x,Matrix.det (asCoordinateMatrix g y)≠0)
    (dΓ : DifferentiableAt ℝ (coordinateRaisedField g) x) :
    actualSmoothCoordinateCurvatureDensity g x=coordinateVolumeDensity (g x)*
      coordinateInvariantScalar (g x)
        (coordinateBilinMatrix (actualTraceRicci (coordinateRaisedField g) x))ᵀ := by
  unfold actualSmoothCoordinateCurvatureDensity smoothScalarDensity coordinateInvariantScalar
  rw [Matrix.transpose_transpose]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Finset.mul_sum,coordinateBilinMatrix,coordinateMetricInverse]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [original_actual_Ricci_trace_is_manuscript_contraction g x h hs detN dΓ i j]
  unfold coordinateMetricInverse
  ring

#print axioms actual_raised_connection_metric_second_jet
#print axioms original_actual_Ricci_trace_is_manuscript_contraction
#print axioms original_actual_density_equals_ricci_trace_contraction
end
end SAQG.Sections.Gravity.ReggeInterpolation
