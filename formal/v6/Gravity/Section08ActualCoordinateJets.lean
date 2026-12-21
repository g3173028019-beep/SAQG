import Gravity.Section08ActualRiemannChart
import Gravity.Section08NormalDensityGuard
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The exact coordinate inverse/connection are formed from the real
metric components. Their derivatives are computed, not stipulated. -/
open Filter Matrix
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicBVP GeodesicEdge
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

private theorem coordEvalSum {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {ι : Type} (s : Finset ι)
    (f : ι→A→L[ℝ]B) (a : A) : (∑ i∈s,f i) a=∑ i∈s,f i a :=
  map_sum (ContinuousLinearMap.apply ℝ B a).toLinearMap f s

private theorem coordEvalSMul {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (r : ℝ) (f : A→L[ℝ]B) (a : A) :
    (r • f) a=r • f a := rfl

def coordDual (i : Fin 4) : Coord→L[ℝ]ℝ := ContinuousLinearMap.proj i

theorem coord_axis_sum (v : Coord) : (∑ i, v i • axis i)=v := by
  funext j
  simp [axis,Finset.sum_apply,Pi.smul_apply]

def coordinateEdgeMetric (G : Matrix4) : EdgeMetric Coord :=
  ∑ i : Fin 4, ∑ j : Fin 4, (coordDual i).smulRight (G i j • coordDual j)

def coordinateRaisedField (g : ComponentField) (x : Coord) : Connection Coord :=
  ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    (coordDual i).smulRight ((coordDual j).smulRight
      (raisedConnection (coordinateMetricInverse (g x)) (actualFirstSpatialMetricJet g x) k i j • axis k))

theorem coordinateEdgeMetric_apply (G : Matrix4) (v w : Coord) :
    coordinateEdgeMetric G v w=∑ i : Fin 4,∑ j : Fin 4,G i j*v i*w j := by
  simp only [coordinateEdgeMetric,coordEvalSum,ContinuousLinearMap.smulRight_apply,
    coordDual,ContinuousLinearMap.proj_apply,coordEvalSMul,smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem coordinateEdgeMetric_basis (G : Matrix4) (i j : Fin 4) :
    coordinateEdgeMetric G (axis i) (axis j)=G i j := by
  simp [coordinateEdgeMetric_apply,axis,Finset.sum_ite_eq',Finset.sum_ite_eq,ite_mul,mul_ite]

theorem coordinateRaisedField_apply (g : ComponentField) (x v w : Coord) (k : Fin 4) :
    coordinateRaisedField g x v w k=∑ i : Fin 4,∑ j : Fin 4,
      raisedConnection (coordinateMetricInverse (g x)) (actualFirstSpatialMetricJet g x) k i j*v i*w j := by
  simp only [coordinateRaisedField,coordEvalSum,ContinuousLinearMap.smulRight_apply,
    coordDual,ContinuousLinearMap.proj_apply,coordEvalSMul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp [axis]
    ring
  · intro l _ E
    simp [axis,E]
  · simp

theorem coordinateRaisedField_basis (g : ComponentField) (x : Coord) (k i j : Fin 4) :
    coordinateRaisedField g x (axis i) (axis j) k=
      raisedConnection (coordinateMetricInverse (g x)) (actualFirstSpatialMetricJet g x) k i j := by
  simp [coordinateRaisedField_apply,axis,Finset.sum_ite_eq',Finset.sum_ite_eq,ite_mul,mul_ite]

abbrev asCoordinateMatrix (g : ComponentField) (x : Coord) : Matrix4 := g x

theorem real_coordinate_det_diff (g : ComponentField) (x : Coord)
    (hg : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) x) :
    DifferentiableAt ℝ (fun y=>Matrix.det (asCoordinateMatrix g y)) x := by
  classical
  have P (σ : Equiv.Perm (Fin 4)) (s : Finset (Fin 4)) :
      DifferentiableAt ℝ (fun y=>∏ i∈s,g y (σ i) i) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s N H =>
      simp only [Finset.prod_insert N]
      change DifferentiableAt ℝ ((fun y=>g y (σ a) a)*(fun y=>∏ i∈s,g y (σ i) i)) x
      exact (hg (σ a) a).mul H
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  change DifferentiableAt ℝ ((fun _=>_) * (fun y=>∏ i : Fin 4,g y (σ i) i)) x
  exact (differentiableAt_const _).mul (P σ Finset.univ)

theorem real_coordinate_inverse_diff (g : ComponentField) (x : Coord)
    (hg : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) x)
    (h : Matrix.det (asCoordinateMatrix g x)≠0) (i j : Fin 4) :
    DifferentiableAt ℝ (fun y=>coordinateMetricInverse (g y) i j) x := by
  let f : ComponentField := fun y=>(asCoordinateMatrix g y).updateRow j (Pi.single i 1)
  have E : (fun y=>coordinateMetricInverse (g y) i j)=
      (fun y=>(Matrix.det (asCoordinateMatrix g y))⁻¹)*(fun y=>Matrix.det (asCoordinateMatrix f y)) := by
    funext y
    change (asCoordinateMatrix g y)⁻¹ i j=
      (Matrix.det (asCoordinateMatrix g y))⁻¹*Matrix.det (asCoordinateMatrix f y)
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  rw [E]
  apply (real_coordinate_det_diff g x hg).inv h |>.mul
  apply real_coordinate_det_diff
  intro a b
  change DifferentiableAt ℝ (fun y=>(asCoordinateMatrix g y).updateRow j (Pi.single i 1) a b) x
  by_cases E : a=j
  · subst a
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simpa only [Matrix.updateRow_ne E] using hg a b

theorem coordinateJet_product (f h : Coord→ℝ) (x v : Coord)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    derivativeIn v (fun y=>f y*h y) x =
      f x*derivativeIn v h x+derivativeIn v f x*h x := by
  unfold derivativeIn
  rw [fderiv_fun_mul hf hh]
  have E (L K : Coord→L[ℝ]ℝ) : (L+K) v=L v+K v := rfl
  simp only [E,coordEvalSMul,smul_eq_mul]
  ring

theorem coordinateJet_sum (f : Fin 4→Coord→ℝ) (x v : Coord)
    (h : ∀ i,DifferentiableAt ℝ (f i) x) :
    derivativeIn v (fun y=>∑ i,f i y) x=∑ i,derivativeIn v (f i) x := by
  unfold derivativeIn
  have H := fderiv_sum (u:=Finset.univ) (fun i _=>h i)
  rw [show (fun y=>∑ i,f i y)=∑ i,f i from by funext z; simp [Finset.sum_apply],H]
  simp [coordEvalSum]

theorem actual_coordinate_inverse_first_jet (g : ComponentField) (x v : Coord)
    (hg : ∀ i j,DifferentiableAt ℝ (fun y=>g y i j) x)
    (h : ∀ᶠ y in 𝓝 x,Matrix.det (g y : Matrix4)≠0) :
    let U := coordinateMetricInverse (g x)
    (fun i j=>derivativeIn v (fun y=>coordinateMetricInverse (g y) i j) x) =
      -(U * (show Matrix4 from fun i j=>derivativeIn v (fun y=>g y i j) x) * U) := by
  let U := coordinateMetricInverse (g x)
  let H : Matrix4 := fun i j=>derivativeIn v (fun y=>g y i j) x
  let W : Matrix4 := fun i j=>derivativeIn v (fun y=>coordinateMetricInverse (g y) i j) x
  have hw (i j : Fin 4) := real_coordinate_inverse_diff g x hg h.self_of_nhds i j
  have invId : U*(asCoordinateMatrix g x)=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.self_of_nhds)
  have Z : H*U+(asCoordinateMatrix g x)*W=0 := by
    apply Matrix.ext
    intro i j
    change (∑ k,H i k*U k j)+(∑ k,g x i k*W k j)=0
    have E : (fun y=>∑ k,g y i k*coordinateMetricInverse (g y) k j)=ᶠ[𝓝 x]
        (fun _=>(1:Matrix4) i j) := by
      filter_upwards [h] with y hy
      have Q : (asCoordinateMatrix g y) * coordinateMetricInverse (g y)=1 :=
        Matrix.mul_nonsing_inv (asCoordinateMatrix g y) (isUnit_iff_ne_zero.mpr hy)
      exact congrArg (fun M : Matrix4=>M i j) Q
    have T := congrArg (fun f : Coord→L[ℝ]ℝ=>f v) E.fderiv_eq
    have TZ : fderiv ℝ (fun _ : Coord=>(1:Matrix4) i j) x=0 := (hasFDerivAt_const ((1:Matrix4) i j) x).fderiv
    change fderiv ℝ (fun y=>∑ k,g y i k*coordinateMetricInverse (g y) k j) x v=
      fderiv ℝ (fun _ : Coord=>(1:Matrix4) i j) x v at T
    rw [TZ] at T
    change derivativeIn v (fun y=>∑ k,g y i k*coordinateMetricInverse (g y) k j) x=0 at T
    have DS := coordinateJet_sum
      (fun k y=>g y i k*coordinateMetricInverse (g y) k j) x v
      (fun k=>(hg i k).mul (hw k j))
    have T' := DS.symm.trans T
    have K (k : Fin 4) : derivativeIn v (fun y=>g y i k*coordinateMetricInverse (g y) k j) x =
        H i k*U k j+g x i k*W k j := by
      exact (coordinateJet_product (fun y=>g y i k) (fun y=>coordinateMetricInverse (g y) k j)
        x v (hg i k) (hw k j)).trans (add_comm _ _)
    have S := Finset.sum_congr rfl (fun k (_ : k∈Finset.univ)=>K k)
    rw [Finset.sum_add_distrib] at S
    exact S.symm.trans T'

  have L : U*(H*U+(asCoordinateMatrix g x)*W)=0 := by rw [Z,mul_zero]
  rw [mul_add,←mul_assoc U (asCoordinateMatrix g x),invId,one_mul,←mul_assoc] at L
  exact eq_neg_of_add_eq_zero_right L

#print axioms coordinateEdgeMetric_basis
#print axioms coordinateRaisedField_basis
#print axioms actual_coordinate_inverse_first_jet
end
end SAQG.Sections.Gravity.ReggeInterpolation
