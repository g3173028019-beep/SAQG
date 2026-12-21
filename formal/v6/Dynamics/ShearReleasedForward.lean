import Dynamics.ShearReleasedApproximation
import Dynamics.ShearAtomicForward
import Dynamics.ShearInverseCompactLimit

/-! §15.1 full forward proof target. The finite positive grid uses an
explicit vanishing constant-density admixture and a vanishing positive
instantaneous term, so no atom sorting with zero residues is assumed.
The compact inverse limit restores actual inertia and has no hidden
zero-frequency atom. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 870000

private def releaseEps (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem releaseEps_pos (n : ℕ) : 0<releaseEps n := by unfold releaseEps; positivity
private theorem releaseEps_zero : Tendsto releaseEps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)

private def rg (n : ℕ) (i : Fin (n+1)) := releasedGridPoint n i.rev
private def releasedRationalRate (n : ℕ) : Fin (n+2)→ℝ :=
  Fin.cons 0 (fun i=> (1-rg n i)/rg n i)
private def releasedRationalWeight (N : Measure ℝ) (d : ℝ) (n : ℕ) : Fin (n+2)→ℝ :=
  Fin.cons (d+releaseEps n) (fun i=>
    ((releasedCompactedWeight N).real (releasedGridCell n i.rev)+releaseEps n^2)/rg n i)

private theorem rg_pos (n : ℕ) (i : Fin (n+1)) : 0<rg n i :=
  (released_grid_point_inside (Nat.le_of_lt_succ i.rev.isLt)).1

private theorem rg_lt_one (n : ℕ) (i : Fin (n+1)) : rg n i<1 :=
  (released_grid_point_inside (Nat.le_of_lt_succ i.rev.isLt)).2

private theorem releasedRationalRate_strict (n : ℕ) : StrictMono (releasedRationalRate n) := by
  intro i j H
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact False.elim ((lt_irrefl _) H)
    | succ j =>
      simpa only [releasedRationalRate,Fin.cons_zero,Fin.cons_succ] using
        div_pos (sub_pos.2 (rg_lt_one n j)) (rg_pos n j)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero i.succ H)
    | succ j =>
      have J : i<j := Fin.succ_lt_succ_iff.1 H
      have T : rg n j<rg n i := by
        unfold rg releasedGridPoint
        have V : ((j.rev.val : ℕ) : ℝ) < ((i.rev.val : ℕ) : ℝ) := by
          have R : j.rev < i.rev := Fin.rev_lt_rev.mpr J
          exact_mod_cast (show j.rev.val < i.rev.val from R)
        exact div_lt_div_of_pos_right (by linarith) (by positivity)
      change (1-rg n i)/rg n i<(1-rg n j)/rg n j
      apply (div_lt_div_iff₀ (rg_pos n i) (rg_pos n j)).2
      nlinarith only [T]

private theorem releasedRationalRate_nonneg (n : ℕ) (i : Fin (n+2)) :
    0≤releasedRationalRate n i := by
  induction i using Fin.cases with
  | zero => simp [releasedRationalRate]
  | succ i =>
    exact div_nonneg (sub_nonneg.2 (rg_lt_one n i).le) (rg_pos n i).le

private theorem releasedRationalWeight_pos (N : Measure ℝ) (d : ℝ) (D : 0≤d)
    (n : ℕ) (i : Fin (n+2)) : 0<releasedRationalWeight N d n i := by
  induction i using Fin.cases with
  | zero => simpa [releasedRationalWeight] using add_pos_of_nonneg_of_pos D (releaseEps_pos n)
  | succ i =>
    change 0<((releasedCompactedWeight N).real (releasedGridCell n i.rev)+releaseEps n^2)/rg n i
    exact div_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg
      (sq_pos_of_pos (releaseEps_pos n))) (rg_pos n i)

def continuumReleasedDen (N : Measure ℝ) (F d z : ℝ) : ℝ :=
  F⁻¹+d*z+∫ t,z/(t+z) ∂N

def gridReleasedDen (N : Measure ℝ) (F d : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  F⁻¹+∑ i,releasedRationalWeight N d n i*(z/(1+releasedRationalRate n i*z))

private theorem released_grid_split (N : Measure ℝ) (F d z : ℝ) (Z : 0<z) (n : ℕ) :
    gridReleasedDen N F d n z= F⁻¹+d*z+releaseEps n*z+
      (∑ i ∈ Finset.range (n+1), releasedApproximateStrength N n i*(z/(releasedApproximatePole n i+z)))+
      releaseEps n^2*(∑ i ∈ Finset.range (n+1), releasedCompactTest z (releasedGridPoint n i)) := by
  let y := fun i=>releasedGridPoint n i
  have eq (i : Fin (n+1)) :
      ((releasedCompactedWeight N).real (releasedGridCell n i)+releaseEps n^2)/y i*
        (z/(1+((1-y i)/y i)*z)) =
      releasedApproximateStrength N n i*(z/(releasedApproximatePole n i+z))+
        releaseEps n^2*releasedCompactTest z (y i) := by
    have I : y i∈Ioo (0:ℝ) 1 := released_grid_point_inside (Nat.le_of_lt_succ i.isLt)
    have l : 0<1-y i := sub_pos.2 I.2
    have R : 0<releasedCompactD z (y i) := add_pos (mul_pos l Z) I.1
    have R1 : 0<1+(1-y i)/y i*z := add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (div_nonneg l.le I.1.le) Z.le)
    have R2 : 0<y i/(1-y i)+z := add_pos (div_pos I.1 l) Z
    unfold releasedApproximateStrength releasedApproximatePole releasedCompactTest releasedCompactD
    change _ = (_/(1-y i))*(z/(y i/(1-y i)+z))+
      releaseEps n^2*(z/((1-y i)*z+y i))
    change 0<(1-y i)*z+y i at R
    field_simp [I.1.ne',l.ne',R.ne',R1.ne',R2.ne']
    ring
  rw [gridReleasedDen,Fin.sum_univ_succ]
  simp only [releasedRationalWeight,releasedRationalRate,Fin.cons_zero,Fin.cons_succ,
    zero_mul,add_zero,div_one]
  have T : (∑ i : Fin (n+1), ((releasedCompactedWeight N).real
      (releasedGridCell n i.rev)+releaseEps n^2)/rg n i*
        (z/(1+((1-rg n i)/rg n i)*z))) =
      ∑ i : Fin (n+1), (releasedApproximateStrength N n (Fin.rev i)*
        (z/(releasedApproximatePole n (Fin.rev i)+z))+
        releaseEps n^2*releasedCompactTest z (y (Fin.rev i))) :=
    Finset.sum_congr rfl (fun i _=>eq i.rev)
  rw [T]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have E (f : Fin (n+1) → ℝ) :
      (∑ i : Fin (n+1), f (Fin.rev i)) = ∑ i : Fin (n+1), f i :=
    Equiv.sum_comp Fin.revPerm f
  let A : ℕ→ℝ := fun i=>releasedApproximateStrength N n i*
    (z/(releasedApproximatePole n i+z))
  let B : ℕ→ℝ := fun i=>releasedCompactTest z (releasedGridPoint n i)
  rw [E (fun i=>A i),E (fun i=>B i)]
  rw [Fin.sum_univ_eq_sum_range A,Fin.sum_univ_eq_sum_range B]
  change F⁻¹+((d+releaseEps n)*z+((∑ i ∈ Finset.range (n+1), A i)+
      releaseEps n^2*(∑ i ∈ Finset.range (n+1), B i))) =
    F⁻¹+d*z+releaseEps n*z+(∑ i ∈ Finset.range (n+1), A i)+
      releaseEps n^2*(∑ i ∈ Finset.range (n+1), B i)
  ring

private theorem gridReleasedDen_tendsto (N : Measure ℝ) (F d z : ℝ)
    (I : Integrable (fun t : ℝ=>(1+t)⁻¹) N) (H : ∀ᵐ t ∂N,0<t) (Z : 0<z) :
    Tendsto (fun n=>gridReleasedDen N F d n z) atTop (𝓝 (continuumReleasedDen N F d z)) := by
  let f := fun n => ∑ i ∈ Finset.range (n+1),
    releasedApproximateStrength N n i*(z/(releasedApproximatePole n i+z))
  let u := fun n => releaseEps n^2*(∑ i ∈ Finset.range (n+1), releasedCompactTest z (releasedGridPoint n i))
  have h : ∀ n, ‖f n-(∫ t,z/(t+z) ∂N)‖≤
      (releasedCompactedWeight N).real univ*(z*(1+z)/(min z 1)^2)*2*releaseEps n := by
    intro n
    have B := (released_actual_atomic_approximation N I H z z Z n).2 z ⟨le_rfl,le_rfl⟩
    rw [Real.norm_eq_abs,abs_sub_comm]
    change _ ≤ _
    convert B using 1
    unfold releaseEps
    ring
  have fL : Tendsto f atTop (𝓝 (∫ t,z/(t+z) ∂N)) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _=>norm_nonneg _) h (by simpa using (releaseEps_zero.const_mul
        ((releasedCompactedWeight N).real univ*(z*(1+z)/(min z 1)^2)*2))))
  have v0 : 0<min z 1 := lt_min Z zero_lt_one
  have Q (n i : ℕ) (I : i<n+1) :
      0≤releasedCompactTest z (releasedGridPoint n i) ∧ releasedCompactTest z (releasedGridPoint n i)≤z/min z 1 := by
    have R := released_grid_point_inside (Nat.le_of_lt_succ I)
    have D := released_compact_den_lower Z le_rfl (Ioo_subset_Icc_self R)
    exact ⟨div_nonneg Z.le (v0.trans_le D).le,div_le_div_of_nonneg_left Z.le v0 D⟩
  have uL : Tendsto u atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i I=>(Q _ _ (Finset.mem_range.1 I)).1)) _
      (by simpa using releaseEps_zero.mul_const (z/min z 1))
    intro n
    have D : (∑ i ∈ Finset.range (n+1), releasedCompactTest z (releasedGridPoint n i))≤
        ((n:ℝ)+1)*(z/min z 1) := by
      convert Finset.sum_le_sum (fun i I=>(Q n i (Finset.mem_range.1 I)).2) using 1
      simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left D (sq_nonneg _)).trans_eq (by
      unfold releaseEps
      field_simp [show (n:ℝ)+1≠0 by positivity])
  have M := (((releaseEps_zero.mul_const z).const_add (F⁻¹+d*z)).add fL).add uL
  simp only [zero_mul,add_zero] at M
  change Tendsto _ atTop (𝓝 (continuumReleasedDen N F d z)) at M
  apply M.congr'
  exact .of_forall fun n=>(released_grid_split N F d z Z n).symm

/-- Source forward Stieltjes representation with the exact original
F, d and positive N. Only convergence at z=1 and no additional gap are
needed to construct the measure; q=0 is ruled out by the static limit. -/
theorem continuum_released_positive_inverse (N : Measure ℝ) (F d : ℝ)
    (F0 : 0<F) (D : 0≤d) (I : Integrable (fun t : ℝ=>(1+t)⁻¹) N) (H : ∀ᵐ t ∂N,0<t) :
    ∃ c≥0, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ s ∂μ,0<s) ∧
      F=c+μ.real univ ∧ ∀ z>0,(continuumReleasedDen N F d z)⁻¹=c+∫ s,s/(s+z) ∂μ := by
  have FO : ∀ n, ∃ c≥0,∃ (s w : Fin (n+2)→ℝ), (∀ i,0<s i∧0<w i) ∧
      (c+∑ i,w i=F) ∧ ∀ z>0,(gridReleasedDen N F d n z)⁻¹=c+∑ i,w i*(s i/(s i+z)) := by
    intro n
    simpa only [gridReleasedDen,inv_inv] using actual_finite_released_positive_inverse (n+1) F⁻¹
      (releasedRationalRate n) (releasedRationalWeight N d n) (inv_pos.2 F0)
      (releasedRationalRate_strict n) (releasedRationalRate_nonneg n) (releasedRationalWeight_pos N d D n)
  choose c C s w P M E using FO
  have L (z : ℝ) (Z : 0<z) : 0<continuumReleasedDen N F d z := by
    unfold continuumReleasedDen
    refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (inv_pos.2 F0) (mul_nonneg D Z.le))
      (integral_nonneg_of_ae ?_)
    exact H.mono (fun _ T=>div_nonneg Z.le (add_pos T Z).le)
  exact actual_positive_inverse_from_finite_laws F F0 c (fun n=>n+2) s w C
    (fun n i=>(P n i).1) (fun n i=>(P n i).2.le) M
    (fun z=>(continuumReleasedDen N F d z)⁻¹) (fun z Z=>
      ((gridReleasedDen_tendsto N F d z I H Z).inv₀ (L z Z).ne').congr'
        (.of_forall fun n=>E n z Z))
    (actual_released_inverse_static_limit N F d F0 I H)

/-- Literal observed-coordinate law in dsp:positive. Positive-axis
convergence at z=1 is sufficient for all z>0. -/
def originalReleasedD (N : Measure ℝ) (F d z : ℝ) : ℝ :=
  d+(F*z)⁻¹+∫ t,(t+z)⁻¹ ∂N

theorem original_released_integrable_at_positive (N : Measure ℝ)
    (I : Integrable (fun t : ℝ=>(1+t)⁻¹) N) (H : ∀ᵐ t ∂N,0<t) (z : ℝ) (Z : 0<z) :
    Integrable (fun t : ℝ=>(t+z)⁻¹) N := by
  let a := min z 1
  have A : 0<a := lt_min Z zero_lt_one
  have M : Measurable (fun t : ℝ=>(t+z)⁻¹) := by fun_prop
  refine (I.const_mul a⁻¹).mono' M.aestronglyMeasurable ?_
  filter_upwards [H] with t T
  have G : a*(1+t)≤t+z := by
    unfold a
    have Z1 := min_le_left z 1
    have U := mul_le_mul_of_nonneg_right (min_le_right z 1) T.le
    nlinarith only [Z1,U]
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (add_pos T Z).le)]
  exact (inv_anti₀ (by positivity) G).trans_eq (by rw [mul_inv_rev,mul_comm])

/-- The exact forward Stieltjes formula in the source variable:
K/z = 1/(zD). Nothing is assumed about μ or its endpoint masses. -/
theorem original_released_law_positive_forward (N : Measure ℝ) (F d : ℝ)
    (F0 : 0<F) (D : 0≤d) (I : Integrable (fun t : ℝ=>(1+t)⁻¹) N)
    (H : ∀ᵐ t ∂N,0<t) :
    ∃ c≥0, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ s ∂μ,0<s) ∧
      F=c+μ.real univ ∧ ∀ z>0,
        0<originalReleasedD N F d z ∧ Integrable (fun t : ℝ=>(t+z)⁻¹) N ∧
        (z*originalReleasedD N F d z)⁻¹=c+∫ s,s/(s+z) ∂μ := by
  obtain ⟨c,C,U,IU,Hμ,E,J⟩ := continuum_released_positive_inverse N F d F0 D I H
  refine ⟨c,C,U,IU,Hμ,E,fun z Z=>?_⟩
  have N0 : 0≤∫ t,(t+z)⁻¹ ∂N :=
    integral_nonneg_of_ae (H.mono (fun _ T=>inv_nonneg.2 (add_pos T Z).le))
  have P : 0<originalReleasedD N F d z :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos D (inv_pos.2 (mul_pos F0 Z))) N0
  refine ⟨P,original_released_integrable_at_positive N I H z Z,?_⟩
  have K : z*originalReleasedD N F d z=continuumReleasedDen N F d z := by
    unfold originalReleasedD continuumReleasedDen
    rw [mul_add,mul_add,←integral_const_mul]
    simp only [div_eq_mul_inv]
    have L : z*(F*z)⁻¹=F⁻¹ := by field_simp [F0.ne',Z.ne']
    rw [L]
    ring
  rw [K]
  exact J z Z

#print axioms continuum_released_positive_inverse
#print axioms original_released_law_positive_forward
end
end SAQG.Full.Dynamics
