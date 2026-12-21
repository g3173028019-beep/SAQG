import S08History

/-! Construct the registered spatial connection from the given metric.
This is the matrix inverse of the actual Koszul covector at each point.
The constructor does not take an independently calibrated connection. -/
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar SimplexStokes GeodesicRescaled GeodesicBVP RegisteredHingeArea
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 850

private theorem sum_eval {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Fin 4→Coord→L[ℝ]V) (x : Coord) : (∑ i,f i) x=∑ i,f i x :=
  map_sum (ContinuousLinearMap.apply ℝ V x).toLinearMap f Finset.univ

private theorem smul_eval {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Coord→L[ℝ]V) (x : Coord) (r : ℝ) : (r • f) x=r • f x := rfl

private theorem add_eval {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : Coord→L[ℝ]V) (x : Coord) : (f+g) x=f x+g x := rfl

def nativeKoszulRhs (B : Coord→L[ℝ]EdgeMetric Coord) (u v : Coord) : Coord :=
  fun i => (B u v (axis i)+B v u (axis i)-B (axis i) u v)/2

def nativeKoszulCovector (B : Coord→L[ℝ]EdgeMetric Coord) : Coord→ₗ[ℝ]Coord→ₗ[ℝ]Coord :=
  LinearMap.mk₂ ℝ (nativeKoszulRhs B)
    (by intro u v w; funext i; simp only [nativeKoszulRhs,Pi.add_apply,map_add,add_eval]; ring)
    (by intro r u v; funext i; simp only [nativeKoszulRhs,Pi.smul_apply,map_smul,smul_eval,smul_eq_mul]; ring)
    (by intro u v w; funext i; simp only [nativeKoszulRhs,Pi.add_apply,map_add,add_eval]; ring)
    (by intro r u v; funext i; simp only [nativeKoszulRhs,Pi.smul_apply,map_smul,smul_eval,smul_eq_mul]; ring)

def nativeLeviCivita (g : ℝ×Coord→EdgeMetric Coord) (p : ℝ×Coord) : Connection Coord :=
  let B := fderiv ℝ (fun y=>g (p.1,y)) p.2
  let M : Coord→ₗ[ℝ]Coord := (frozenCovectorMatrix (g p))⁻¹.mulVecLin
  let R : Coord→ₗ[ℝ]Coord→ₗ[ℝ]Coord := 
    LinearMap.mk₂ ℝ (fun u v => M (nativeKoszulCovector B u v))
      (by intro u v w; rw [map_add,LinearMap.add_apply,map_add])
      (by intro r u v; rw [map_smul,LinearMap.smul_apply,map_smul])
      (by intro u v w; rw [map_add,map_add])
      (by intro r u v; rw [map_smul,map_smul])
  ((LinearMap.toContinuousLinearMap.toLinearMap :
    (Coord →ₗ[ℝ] Coord) →ₗ[ℝ] (Coord →L[ℝ] Coord)).comp R).toContinuousLinearMap

theorem nativeLeviCivita_koszul (g : ℝ×Coord→EdgeMetric Coord)
    (nd : ∀ p,(frozenCovectorMatrix (g p)).det≠0) :
    NativeKoszul g (nativeLeviCivita g) := by
  intro t x u v w B
  let M := frozenCovectorMatrix (g (t,x))
  let Γ := nativeLeviCivita g (t,x)
  have vec : M.mulVec (Γ u v)=nativeKoszulRhs B u v := by
    change M.mulVec (M⁻¹.mulVec (nativeKoszulRhs B u v))=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (nd (t,x))),Matrix.one_mulVec]
  have axisEq (i : Fin 4) :
      2*g (t,x) (Γ u v) (axis i)=B u v (axis i)+B v u (axis i)-B (axis i) u v := by
    have E := congrFun ((frozenCovectorMatrix_mulVec (g (t,x)) (Γ u v)).symm.trans vec) i
    change g (t,x) (Γ u v) (axis i)=(B u v (axis i)+B v u (axis i)-B (axis i) u v)/2 at E
    rw [E]
    ring
  change 2*g (t,x) (Γ u v) w=B u v w+B v u w-B w u v
  rw [←coord_axis_sum w]
  simp only [map_sum,map_smul,sum_eval,smul_eval,smul_eq_mul,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination w i * axisEq i

theorem nativeLeviCivita_unique (g : ℝ×Coord→EdgeMetric Coord)
    (nd : ∀ p,(frozenCovectorMatrix (g p)).det≠0)
    (Γ : ℝ×Coord→Connection Coord) (law : NativeKoszul g Γ) :
    Γ=nativeLeviCivita g := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have eq : (frozenCovectorMatrix (g p)).mulVec (Γ p u v)=
      (frozenCovectorMatrix (g p)).mulVec (nativeLeviCivita g p u v) := by
    rw [frozenCovectorMatrix_mulVec,frozenCovectorMatrix_mulVec]
    funext i
    exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) ((law p.1 p.2 u v (axis i)).trans
      (nativeLeviCivita_koszul g nd p.1 p.2 u v (axis i)).symm)
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (nd p))) eq

#print axioms nativeLeviCivita_koszul
#print axioms nativeLeviCivita_unique
end
end SAQG.Sections.Gravity.ReggeInterpolation
