import Gravity.Section27TorusFourierPoisson
import Gravity.Section27LocalPoissonCutoff

/-! A genuine local real Euclidean Poisson particular for arbitrary
smooth prescribed chart data. No choice of a fundamental solution or
assumption of a smooth inverse is needed. -/
namespace SAQG.Gravity.Section27Fourier
open Set Filter Metric
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2600000

def euclideanLap (F : Plane→ℝ) (x : Plane) : ℝ :=
  rectangularLap (fun _=>1) F x

theorem euclideanLap_eq_partials (F : Plane→ℝ) (H : ContDiff ℝ 2 F) (x : Plane) :
    euclideanLap F x = axisPartial (axisPartial F 0) 0 x + axisPartial (axisPartial F 1) 1 x := by
  unfold euclideanLap
  rw [rectangularLap_eq_partials _ F H]
  simp

/-- Classical Euclidean Laplacian scaling with the *square* of the
uniform affine dilation, including its exact sign. -/
theorem euclideanLap_affine (U : Plane→ℝ) (H : ContDiff ℝ 2 U) (a x : Plane) (s : ℝ) :
    euclideanLap (fun y=>U (a+s • y)) x = s^2*euclideanLap U (a+s • x) := by
  let U₀ := fun y=>U (a+y)
  have H₀ : ContDiff ℝ 2 U₀ := H.comp (contDiff_const.add contDiff_id)
  have E := congrFun (iteratedFDeriv_comp_const_smul s H₀) x
  change iteratedFDeriv ℝ 2 (fun y=>U (a+s • y)) x =
    s^2 • iteratedFDeriv ℝ 2 U₀ (s • x) at E
  have G : iteratedFDeriv ℝ 2 U₀ (s • x)=iteratedFDeriv ℝ 2 U (a+s • x) :=
    iteratedFDeriv_comp_add_left 2 a (s • x)
  unfold euclideanLap rectangularLap
  rw [E,G,map_smul]
  rfl

private def toPhysical (c : Plane) (r : ℝ) (x : Plane) : Plane :=
  c+r • (x-chartCenter)

private def toUnit (c : Plane) (r : ℝ) (x : Plane) : Plane :=
  chartCenter+r⁻¹ • (x-c)

private theorem toPhysical_smooth (c : Plane) (r : ℝ) :
    ContDiff ℝ ∞ (toPhysical c r) := by
  unfold toPhysical
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul r)

private theorem toUnit_smooth (c : Plane) (r : ℝ) :
    ContDiff ℝ ∞ (toUnit c r) := by
  unfold toUnit
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

private theorem toPhysical_toUnit (c : Plane) {r : ℝ} (R : r≠0) (x : Plane) :
    toPhysical c r (toUnit c r x)=x := by
  unfold toPhysical toUnit
  rw [add_comm chartCenter,add_sub_cancel_right,smul_smul,mul_inv_cancel₀ R,one_smul]
  abel

private theorem toPhysical_maps (c : Plane) {r : ℝ} (R : 0<r) :
    MapsTo (toPhysical c r) (ball chartCenter (1/8)) (ball c r) := by
  intro x X
  rw [mem_ball_iff_norm] at X ⊢
  unfold toPhysical
  rw [add_comm c,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos R]
  exact (mul_lt_mul_of_pos_left X R).trans (by nlinarith only [R])

private theorem toUnit_maps_small (c : Plane) {r : ℝ} (R : 0<r) :
    MapsTo (toUnit c r) (ball c (r/32)) (closedBall chartCenter (1/32)) := by
  intro x X
  rw [mem_ball_iff_norm] at X
  rw [mem_closedBall_iff_norm]
  unfold toUnit
  rw [add_comm chartCenter,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 R)]
  rw [←div_eq_inv_mul]
  exact ((div_lt_iff₀ R).2 (by linarith only [X])).le

/-- An arbitrary smooth prescribed source on an open Euclidean chart
has a real C∞ particular on a true smaller ball at any specified point.
The source is not required to have zero mean on the physical chart. -/
theorem actual_local_euclidean_poisson_particular
    (Q : Plane→ℝ) (O : Set Plane) (HO : IsOpen O) (c : Plane) (cO : c∈O)
    (HQ : ContDiffOn ℝ ∞ Q O) :
    ∃ ρ : ℝ, 0<ρ ∧ ball c ρ⊆O ∧
      ∃ U : Plane→ℝ, ContDiff ℝ ∞ U ∧ EqOn (euclideanLap U) Q (ball c ρ) := by
  obtain ⟨r,R,RO⟩ := Metric.isOpen_iff.1 HO c cO
  let Q₀ := fun x=>r^2*Q (toPhysical c r x)
  have H₀ : ContDiffOn ℝ ∞ Q₀ (ball chartCenter (1/8)) :=
    contDiffOn_const.mul (HQ.comp (toPhysical_smooth c r).contDiffOn ((toPhysical_maps c R).mono_right RO))
  obtain ⟨G,PG,HG,ZG,EG⟩ := actual_unitSquare_mean_zero_local_preparation Q₀ H₀
  obtain ⟨V,_,HV,VE⟩ := actual_real_rectangular_poisson_solution G PG HG (fun _=>1)
    (fun _=>by norm_num) ZG
  let U := fun x=>V (toUnit c r x)
  refine ⟨r/32,by positivity,
    (ball_subset_ball (by linarith only [R] : r/32≤r)).trans RO,
    U,HV.comp (toUnit_smooth c r),?_⟩
  intro x X
  have XV : toUnit c r x∈closedBall chartCenter (1/32) := toUnit_maps_small c R X
  have Alias : (fun y=>V ((chartCenter-r⁻¹ • c)+r⁻¹ • y))=U := by
    funext y
    unfold U toUnit
    rw [smul_sub]
    congr 1
    abel
  have Y : (chartCenter-r⁻¹ • c)+r⁻¹ • x = toUnit c r x := by
    unfold toUnit
    rw [smul_sub]
    abel
  have S := euclideanLap_affine V (HV.of_le (by simp)) (chartCenter-r⁻¹ • c) x r⁻¹
  rw [Alias,Y] at S
  change euclideanLap U x=Q x
  rw [S]
  change (r⁻¹)^2*rectangularLap (fun _=>1) V (toUnit c r x)=_
  rw [VE,EG XV]
  change (r⁻¹)^2*(r^2*Q (toPhysical c r (toUnit c r x)))=Q x
  rw [toPhysical_toUnit c R.ne']
  field_simp [R.ne']

#print axioms euclideanLap_eq_partials
#print axioms euclideanLap_affine
#print axioms actual_local_euclidean_poisson_particular

end
end SAQG.Gravity.Section27Fourier
