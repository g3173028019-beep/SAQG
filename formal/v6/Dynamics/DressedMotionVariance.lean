import Dynamics.DressedMotionPortJet

/-! Source §18.08: strict transverse geometry for any two distinct
visible physical masses, including arbitrary signs of the input column. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mountMeasuredRoot (S : SpectralPort ι) (m : ℝ) := Real.sqrt (dressedFluxScale S m)

def complianceNumerator (S : SpectralPort ι) (m : ℝ) :=
  ∑ i, S.p i*mountMeasuredRoot S (S.mass i)/(S.mass i+m)

def complianceRatio (S : SpectralPort ι) (m : ℝ) :=
  complianceNumerator S m / mountMeasuredRoot S m

private theorem mount_exists_visible (S : SpectralPort ι) : ∃ i, 0<S.p i := by
  by_contra! h
  have hZ (i : ι) : S.p i=0 := le_antisymm (h i) (S.p_nonneg i)
  have he := S.p_unit
  simp [hZ] at he

private theorem physical_root_positive (S : SpectralPort ι) {m : ℝ} (hm : 0<m) :
    0<mountMeasuredRoot S m :=
  Real.sqrt_pos.2 (dressedFluxScale_positive S hm)

private theorem compliance_numerator_strict (S : SpectralPort ι) {u v : ℝ}
    (hu : 0<u) (h : u<v) :
    complianceNumerator S v<complianceNumerator S u := by
  obtain ⟨j,hj⟩ := mount_exists_visible S
  unfold complianceNumerator
  apply Finset.sum_lt_sum
  · intro i _
    exact div_le_div_of_nonneg_left
      (mul_nonneg (S.p_nonneg i) (physical_root_positive S (S.positive i)).le)
      (add_pos (S.positive i) hu) (add_le_add (le_refl _) h.le)
  · exact ⟨j,Finset.mem_univ _,div_lt_div_of_pos_left
      (mul_pos hj (physical_root_positive S (S.positive j))) (add_pos (S.positive j) hu)
      (add_lt_add_of_le_of_lt (le_refl _) h)⟩

private theorem compliance_numerator_nonnegative (S : SpectralPort ι) {v : ℝ} (hv : 0<v) :
    0≤complianceNumerator S v :=
  Finset.sum_nonneg fun i _ => div_nonneg
    (mul_nonneg (S.p_nonneg i) (physical_root_positive S (S.positive i)).le)
    (add_pos (S.positive i) hv).le

private theorem dressed_flux_positive_mass_increases (S : SpectralPort ι) {u v : ℝ}
    (hu : 0<u) (h : u<v) :
    dressedFluxScale S u<dressedFluxScale S v := by
  obtain ⟨j,hj⟩ := mount_exists_visible S
  let f := fun m i => S.p i*(m/(S.mass i+m))
  have hae (m : ℝ) : dressedFluxScale S m=2*∑ i, f m i := by
    unfold dressedFluxScale dressedPhi
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,div_eq_mul_inv]
    ring
  have hle (i : ι) : u/(S.mass i+u)<v/(S.mass i+v) := by
    rw [div_lt_div_iff₀ (add_pos (S.positive i) hu) (add_pos (S.positive i) (hu.trans h))]
    nlinarith [mul_pos (S.positive i) (sub_pos.mpr h)]
  rw [hae,hae]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i).le (S.p_nonneg i))
    ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (hle j) hj⟩

theorem actual_compliance_ratio_decreases (S : SpectralPort ι) {u v : ℝ} (hu : 0<u) (h : u<v) :
    complianceRatio S v<complianceRatio S u := by
  have hR : mountMeasuredRoot S u<mountMeasuredRoot S v :=
    Real.sqrt_lt_sqrt (dressedFluxScale_positive S hu).le (dressed_flux_positive_mass_increases S hu h)
  unfold complianceRatio
  calc
    _ ≤ complianceNumerator S v / mountMeasuredRoot S u :=
      div_le_div_of_nonneg_left (compliance_numerator_nonnegative S (hu.trans h))
        (physical_root_positive S hu) hR.le
    _ < _ := div_lt_div_of_pos_right (compliance_numerator_strict S hu h) (physical_root_positive S hu)

theorem actual_compliance_ratio_from_visible_coordinate (S : SpectralPort ι)
    (j : ι) (hj : S.column j≠0) :
    (measuredMountCompliance S *ᵥ actualUnloadedMountVector S) j / actualUnloadedMountVector S j =
      complianceRatio S (S.mass j) := by
  have hR : 0<mountMeasuredRoot S (S.mass j) := physical_root_positive S (S.positive j)
  have hL : (measuredMountCompliance S *ᵥ actualUnloadedMountVector S) j=
      S.column j*complianceNumerator S (S.mass j) := by
    unfold complianceNumerator
    rw [Finset.mul_sum]
    simp only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [measuredMountCompliance,actualUnloadedMountVector,mountMeasuredRoot,SpectralPort.p,
      div_eq_mul_inv]
    rw [add_comm (S.mass i) (S.mass j)]
    ring
  rw [hL]
  change S.column j*complianceNumerator S (S.mass j)/(mountMeasuredRoot S (S.mass j)*S.column j)=_
  unfold complianceRatio
  field_simp [hj,hR.ne'] <;> ring

theorem actual_unloaded_mount_unit_vector (S : SpectralPort ι) :
    ∑ i, actualUnloadedMountVector S i^2=1 := by
  rw [←S.w_unit]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualUnloadedMountVector,mul_pow,Real.sq_sqrt (dressedFluxScale_positive S (S.positive i)).le]
  exact actual_dressed_zero_weight S i

def actualMountVelocityVector (S : SpectralPort ι) : ι→ℝ :=
  measuredMountCompliance S *ᵥ actualUnloadedMountVector S

def actualMountMotionInner (S : SpectralPort ι) : ℝ :=
  ∑ i, actualUnloadedMountVector S i*actualMountVelocityVector S i

def actualMountTransverse (S : SpectralPort ι) (i : ι) : ℝ :=
  actualMountVelocityVector S i-actualMountMotionInner S*actualUnloadedMountVector S i

def actualMountTransverseVariance (S : SpectralPort ι) : ℝ :=
  (∑ i, actualMountVelocityVector S i^2)-(actualMountMotionInner S)^2

theorem actual_dressed_transverse_variance_exact (S : SpectralPort ι) :
    actualMountTransverseVariance S=∑ i, actualMountTransverse S i^2 := by
  let c := actualMountMotionInner S
  let v := actualUnloadedMountVector S
  let z := actualMountVelocityVector S
  change (∑ i, z i^2)-c^2=∑ i, (z i-c*v i)^2
  calc
    _ = (∑ i, z i^2)-(2*c)*(∑ i, v i*z i)+c^2*(∑ i, v i^2) := by
      rw [show (∑ i, v i*z i)=c from rfl,actual_unloaded_mount_unit_vector S]
      ring
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem actual_dressed_transverse_variance_strict (S : SpectralPort ι)
    (i j : ι) (hi : S.column i≠0) (hj : S.column j≠0) (hm : S.mass i<S.mass j) :
    0<actualMountTransverseVariance S := by
  rw [actual_dressed_transverse_variance_exact]
  let v := actualUnloadedMountVector S
  let z := actualMountVelocityVector S
  let c := actualMountMotionInner S
  have hratio (k : ι) (hk : S.column k≠0) (hzero : actualMountTransverse S k=0) :
      complianceRatio S (S.mass k)=c := by
    rw [←actual_compliance_ratio_from_visible_coordinate S k hk]
    change z k/v k=c
    have hv : v k≠0 := mul_ne_zero (physical_root_positive S (S.positive k)).ne' hk
    exact (div_eq_iff hv).2 (sub_eq_zero.mp hzero)
  have hne : ∃ k, actualMountTransverse S k≠0 := by
    by_contra! h
    have hlt := actual_compliance_ratio_decreases S (S.positive i) hm
    rw [hratio i hi (h i),hratio j hj (h j)] at hlt
    exact (lt_irrefl _ hlt).elim
  obtain ⟨k,hk⟩ := hne
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k,Finset.mem_univ _,sq_pos_of_ne_zero hk⟩

#print axioms actual_compliance_ratio_from_visible_coordinate
#print axioms actual_dressed_transverse_variance_exact
#print axioms actual_dressed_transverse_variance_strict
end SAQG.Full.Dynamics
