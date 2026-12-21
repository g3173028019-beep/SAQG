import Dynamics.PressureDirection

/-! Real norm-preserving divider for the actual aligned pressure ray.
It is a specified held apparatus, not arbitrary motion or an interaction
between distinct outgoing particle energies. -/
noncomputable section
open scoped BigOperators
namespace SAQG.Full.Dynamics.PressureLineMoments

abbrev Strain := Fin 5 → ℝ

def pressureAxis (n h : Strain) : Strain := alignedPressureReadout 3 n h

def pressureTransmit (e : ℝ) (n h : Strain) : Strain :=
  fun i => Real.sqrt e * pressureAxis n h i

def orientationTransmit (e : ℝ) (n h : Strain) : Strain :=
  fun i => h i+(Real.sqrt (1-e)-1)*pressureAxis n h i

private theorem normSq_expand (h P : Strain) (c : ℝ) :
    polarizationDot (fun i => h i+c*P i) (fun i => h i+c*P i) =
      polarizationDot h h+2*c*polarizationDot h P+c^2*polarizationDot P P := by
  unfold polarizationDot
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem rayDot_scale (h n : Strain) (k : ℝ) :
    polarizationDot h (fun i => k*n i) = k*polarizationDot h n := by
  unfold polarizationDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private theorem rayDot_comm (h n : Strain) :
    polarizationDot h n = polarizationDot n h := by
  unfold polarizationDot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem rayDot_selfScale (n : Strain) (k : ℝ) :
    polarizationDot (fun i => k*n i) (fun i => k*n i) = k^2*polarizationDot n n := by
  unfold polarizationDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem physical_axis_split (x y z : ℝ) (hn : x^2+y^2+z^2=1) (h : Strain) :
    let n := strainRay x y z
    let P := pressureAxis n h
    polarizationDot h P = polarizationDot P P ∧
      polarizationDot (fun i => h i-P i) P=0 := by
  dsimp only
  let n := strainRay x y z
  let P := pressureAxis n h
  have hn₂ : polarizationDot n n=1/3 := by
    unfold n
    rw [real_strain_ray_normSq,hn]
    norm_num
  have H : polarizationDot h P=polarizationDot P P := by
    unfold P pressureAxis alignedPressureReadout
    rw [rayDot_scale,rayDot_selfScale,hn₂,rayDot_comm h n]
    ring
  refine ⟨H, ?_⟩
  have HS : polarizationDot (fun i => h i-P i) P =
      polarizationDot h P-polarizationDot P P := by
    unfold polarizationDot
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
  rw [HS,H,sub_self]

theorem physical_aligned_divider_norm_exact (x y z e : ℝ)
    (hn : x^2+y^2+z^2=1) (he : 0≤e) (he' : e≤1) (h : Strain) :
    let n := strainRay x y z
    polarizationDot (pressureTransmit e n h) (pressureTransmit e n h) +
      polarizationDot (orientationTransmit e n h) (orientationTransmit e n h) =
        polarizationDot h h := by
  dsimp only
  let n := strainRay x y z
  let P := pressureAxis n h
  have H : polarizationDot h P=polarizationDot P P :=
    (physical_axis_split x y z hn h).1
  unfold pressureTransmit orientationTransmit
  rw [rayDot_selfScale,normSq_expand,Real.sq_sqrt he,H]
  have hs : (Real.sqrt (1-e))^2=1-e := Real.sq_sqrt (sub_nonneg.2 he')
  linear_combination polarizationDot P P * hs

theorem physical_aligned_divider_axis_gains (x y z e : ℝ) (hn : x^2+y^2+z^2=1) :
    let n := strainRay x y z
    pressureTransmit e n n=(fun i => Real.sqrt e*n i) ∧
      orientationTransmit e n n=(fun i => Real.sqrt (1-e)*n i) := by
  dsimp only
  let n := strainRay x y z
  have hP : pressureAxis n n=n := by
    unfold pressureAxis
    have hA := aligned_response_on_its_axis 3 x y z hn
    unfold n
    rw [hA]
    funext i
    norm_num
  constructor <;> funext i
  · unfold pressureTransmit
    rw [hP]
  · unfold orientationTransmit
    rw [hP]
    ring

#print axioms physical_axis_split
#print axioms physical_aligned_divider_norm_exact
#print axioms physical_aligned_divider_axis_gains
end SAQG.Full.Dynamics.PressureLineMoments
