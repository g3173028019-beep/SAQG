import Causal.ActualAllHeightInterior
import Causal.UniformActualCutMargins

/-! Exact uniform positive tangent Gram determinants for the 24
*actual* exterior hinges, separated from the normal-plane estimates.
The side hinges use the identical frozen shell, not a fitted bound. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 2400000

def exteriorConePoint {K : Type*} [Field K] (p : K) (i : Link) : K×K×K×K :=
  let r := obliqueReferencePoint K (.shell i)
  (-p,r.2.1,r.2.2.1,r.2.2.2)

def exteriorConeTangent {K : Type*} [Field K] (p : K) (e : ShellEdge) : K :=
  let u := exteriorConePoint p e.first
  let v := exteriorConePoint p e.second
  referenceMetric u u*referenceMetric v v-(referenceMetric u v)^2

def exteriorConeC0 (e : ShellEdge) : ℚ := exteriorConeTangent 0 e
def exteriorConeC1 (e : ShellEdge) : ℚ := (exteriorConeTangent 1 e-exteriorConeTangent (-1) e)/2
def exteriorConeC2 (e : ShellEdge) : ℚ := (exteriorConeTangent 1 e+exteriorConeTangent (-1) e-2*exteriorConeC0 e)/2

def exteriorConeLower (e : ShellEdge) : ℚ :=
  exteriorConeC0 e+min (exteriorConeC1 e) (3*exteriorConeC1 e)+min (exteriorConeC2 e) (9*exteriorConeC2 e)

theorem exact_exterior_cone_lower : ∀ e, 1/2≤exteriorConeLower e := by decide +kernel

private theorem exterior_cone_is_quadratic (p : ℝ) (e : ShellEdge) :
    exteriorConeTangent p e=(exteriorConeC0 e:ℝ)+(exteriorConeC1 e:ℝ)*p+(exteriorConeC2 e:ℝ)*p^2 := by
  cases e <;> rename_i i <;> fin_cases i <;>
    norm_num [exteriorConeTangent,exteriorConePoint,exteriorConeC0,exteriorConeC1,exteriorConeC2,
      ShellEdge.first,ShellEdge.second,equatorialVertex,obliqueReferencePoint,referenceMetric,
      referenceAlpha,obliqueEuclidean,referenceTiltForm] <;> ring

private theorem exterior_min_endpoint_mul_lower (a x y : ℝ) (h₁ : 1≤x) (h₂ : x≤y) :
    min a (y*a)≤a*x := by
  by_cases n : 0≤a
  · exact (min_le_left _ _).trans (by simpa using mul_le_mul_of_nonneg_left h₁ n)
  · exact (min_le_right _ _).trans
      (by simpa only [mul_comm y a] using mul_le_mul_of_nonpos_left h₂ (le_of_not_ge n))

theorem actual_uniform_exterior_cone_tangent (e : ShellEdge) {p : ℝ} (h₁ : 1≤p) (h₃ : p≤3) :
    1/2≤exteriorConeTangent p e := by
  have P : 1≤p^2 := by nlinarith
  have Q : p^2≤9 := by nlinarith
  have A := exterior_min_endpoint_mul_lower (exteriorConeC1 e:ℝ) p 3 h₁ h₃
  have B := exterior_min_endpoint_mul_lower (exteriorConeC2 e:ℝ) (p^2) 9 P Q
  have C : (((1/2 : ℚ):ℝ))≤(exteriorConeLower e:ℝ) := Rat.cast_le.2 (exact_exterior_cone_lower e)
  unfold exteriorConeLower at C
  push_cast [Rat.cast_min] at C
  rw [exterior_cone_is_quadratic]
  linarith

theorem actual_shell_apex_equals_exterior_cone_point (p : ℝ) (l : Link) :
    heightShellApex p (actualShellVector l)=exteriorConePoint p l := by
  cases l <;> simp [heightShellApex,actualShellVector,exteriorConePoint,obliqueReferencePoint]

theorem actual_height_old_hinge_tangent_reads_cone (x y : ℝ) (e : ShellEdge) :
    registeredExteriorTangentDet (heightRegistration x y) (.old e)=exteriorConeTangent x e := by
  unfold registeredExteriorTangentDet registeredExteriorTangentDetOf
  simp only [actual_all_height_length_read,actual_height_metric_polarization,RegisteredOpenHinge.base,
    RegisteredOpenHinge.edge,actual_height_diff_old_shell]
  change referenceMetric (heightShellApex x (actualShellVector e.first)) (heightShellApex x (actualShellVector e.first))*
    referenceMetric (heightShellApex x (actualShellVector e.second)) (heightShellApex x (actualShellVector e.second)) -
    referenceMetric (heightShellApex x (actualShellVector e.first)) (heightShellApex x (actualShellVector e.second))^2=_
  simp only [actual_shell_apex_equals_exterior_cone_point,exteriorConeTangent]

theorem actual_height_new_hinge_tangent_reads_cone (x y : ℝ) (e : ShellEdge) :
    registeredExteriorTangentDet (heightRegistration x y) (.new e)=exteriorConeTangent y e := by
  unfold registeredExteriorTangentDet registeredExteriorTangentDetOf
  simp only [actual_all_height_length_read,actual_height_metric_polarization,RegisteredOpenHinge.base,
    RegisteredOpenHinge.edge,actual_height_diff_new_shell]
  change referenceMetric (heightShellApex y (actualShellVector e.first)) (heightShellApex y (actualShellVector e.first))*
    referenceMetric (heightShellApex y (actualShellVector e.second)) (heightShellApex y (actualShellVector e.second)) -
    referenceMetric (heightShellApex y (actualShellVector e.first)) (heightShellApex y (actualShellVector e.second))^2=_
  simp only [actual_shell_apex_equals_exterior_cone_point,exteriorConeTangent]

theorem actual_height_side_hinge_tangent_fixed (x y : ℝ) (b : Bool) (m : Fin 3) :
    registeredExteriorTangentDet (heightRegistration x y) (.side b m)=registeredExteriorTangentDet 0 (.side b m) := by
  have R := actual_height_registration_reads_concrete .first
  norm_num [chronOld,chronNew] at R
  rw [actual_first_chronological_reference] at R
  rw [← R]
  unfold registeredExteriorTangentDet registeredExteriorTangentDetOf
  simp only [actual_all_height_length_read,RegisteredOpenHinge.base,RegisteredOpenHinge.edge]
  rfl

theorem actual_all_height_exterior_tangent_positive {x y : ℝ}
    (X : 1≤x) (X' : x≤3) (Y : 1≤y) (Y' : y≤3) (h : RegisteredOpenHinge) :
    0<registeredExteriorTangentDet (heightRegistration x y) h := by
  cases h with
  | old e =>
    rw [actual_height_old_hinge_tangent_reads_cone]
    exact lt_of_lt_of_le (by norm_num) (actual_uniform_exterior_cone_tangent e X X')
  | new e =>
    rw [actual_height_new_hinge_tangent_reads_cone]
    exact lt_of_lt_of_le (by norm_num) (actual_uniform_exterior_cone_tangent e Y Y')
  | side b m =>
    rw [actual_height_side_hinge_tangent_fixed]
    exact (actual_exterior_branch_eventually_open.self_of_nhds (.side b m)).1

#print axioms actual_uniform_exterior_cone_tangent
#print axioms actual_all_height_exterior_tangent_positive
end
end SAQG.Causal.FacetTransport
