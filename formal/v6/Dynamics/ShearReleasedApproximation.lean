import Dynamics.ShearReleasedAtomicSigns
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §15.1 forward direction: positive finite released approximants on
every compact positive momentum interval. The original possibly
infinite N is weighted by its true z=1 kernel before compactifying.
All atoms stay at actual positive finite t; no missing endpoint mass
is asserted to have an inverse representation by this theorem alone. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 690000

def releasedCompactD (z r : ℝ) : ℝ := (1-r)*z+r
def releasedCompactTest (z r : ℝ) : ℝ := z/releasedCompactD z r

theorem released_compact_den_lower {z r a : ℝ}
    (_A : 0<a) (Z : a≤z) (R : r∈Icc (0:ℝ) 1) : min a 1≤releasedCompactD z r := by
  have Z' := (min_le_left a 1).trans Z
  have O := min_le_right a 1
  have U := mul_le_mul_of_nonneg_left Z' (sub_nonneg.2 R.2)
  have V := mul_le_mul_of_nonneg_left O R.1
  unfold releasedCompactD
  nlinarith only [U,V]

private theorem released_compact_test_lip {a b z p q : ℝ}
    (A : 0<a) (Z : z∈Icc a b) (P : p∈Icc (0:ℝ) 1) (Q : q∈Icc (0:ℝ) 1) :
    |releasedCompactTest z p-releasedCompactTest z q|≤
      (b*(1+b)/(min a 1)^2)*|p-q| := by
  let e := min a 1
  have E : 0<e := lt_min A zero_lt_one
  have P1 : e≤releasedCompactD z p := released_compact_den_lower A Z.1 P
  have Q1 : e≤releasedCompactD z q := released_compact_den_lower A Z.1 Q
  have P0 := E.trans_le P1
  have Q0 := E.trans_le Q1
  have Z0 := A.trans_le Z.1
  have B0 := Z0.trans_le Z.2
  have L : |1-z|≤1+b := abs_le.2 ⟨by linarith [Z.2],by linarith⟩
  have R : releasedCompactTest z p-releasedCompactTest z q =
      z*(z-1)*(p-q)/(releasedCompactD z p*releasedCompactD z q) := by
    unfold releasedCompactTest
    field_simp [P0.ne',Q0.ne']
    unfold releasedCompactD
    ring
  have H : e^2≤releasedCompactD z p*releasedCompactD z q := by
    rw [pow_two]
    exact mul_le_mul P1 Q1 E.le P0.le
  rw [R,abs_div,abs_mul,abs_mul,abs_of_pos Z0,abs_of_pos (mul_pos P0 Q0)]
  rw [show |z-1|=|1-z| by rw [abs_sub_comm],mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (mul_le_mul Z.2 L (abs_nonneg _) B0.le)
      (mul_nonneg P0.le Q0.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos E) H)) (abs_nonneg _)

def releasedGridIndex (n : ℕ) (r : ℝ) : ℕ := ⌊(n:ℝ)*r⌋₊
def releasedGridPoint (n i : ℕ) : ℝ := ((i:ℝ)+1/2)/((n:ℝ)+1)
def releasedGridCell (n i : ℕ) : Set ℝ := {r | releasedGridIndex n r=i}

private theorem released_grid_measurable (n : ℕ) : Measurable (releasedGridIndex n) :=
  Nat.measurable_floor.comp (measurable_const.mul measurable_id)

private theorem released_grid_index_le {n : ℕ} {r : ℝ} (R : r∈Icc (0:ℝ) 1) :
    releasedGridIndex n r≤n := by
  unfold releasedGridIndex
  have H : (n:ℝ)*r≤n := mul_le_of_le_one_right (by positivity) R.2
  simpa using Nat.floor_mono H

theorem released_grid_point_inside {n i : ℕ} (H : i≤n) :
    releasedGridPoint n i∈Ioo (0:ℝ) 1 := by
  have Q : (i:ℝ)≤n := by exact_mod_cast H
  refine ⟨by unfold releasedGridPoint; positivity,?_⟩
  apply (div_lt_one (by positivity)).2
  linarith

private theorem released_grid_error (n : ℕ) {r : ℝ} (R : r∈Icc (0:ℝ) 1) :
    |releasedGridPoint n (releasedGridIndex n r)-r|≤2/((n:ℝ)+1) := by
  have r0 : 0≤(n:ℝ)*r := mul_nonneg (by positivity) R.1
  have F := Nat.floor_le r0
  have U := Nat.lt_floor_add_one ((n:ℝ)*r)
  have E : releasedGridPoint n (releasedGridIndex n r)-r =
      (((releasedGridIndex n r:ℕ):ℝ)-(n:ℝ)*r+(1/2-r))/((n:ℝ)+1) := by
    unfold releasedGridPoint
    field_simp
    ring
  rw [E,abs_div,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.2 ⟨by unfold releasedGridIndex; linarith [F,U,R.1,R.2],
    by unfold releasedGridIndex; linarith [F,U,R.1,R.2]⟩

private theorem released_grid_quadrature (ν : Measure ℝ) [IsFiniteMeasure ν]
    (N : ∀ᵐ r ∂ν, r∈Icc (0:ℝ) 1) (n : ℕ) (g : ℝ→ℝ) :
    (∫ r,g (releasedGridPoint n (releasedGridIndex n r)) ∂ν)=
      ∑ i ∈Finset.range (n+1), ν.real (releasedGridCell n i)*g (releasedGridPoint n i) := by
  classical
  let f (i : ℕ) := (releasedGridCell n i).indicator (fun _ => g (releasedGridPoint n i))
  have C (i : ℕ) : MeasurableSet (releasedGridCell n i) :=
    measurableSet_eq_fun (released_grid_measurable n) measurable_const
  have T (i : ℕ) : Integrable (f i) ν := (integrable_const _).indicator (C i)
  have E : (fun r => g (releasedGridPoint n (releasedGridIndex n r))) =ᵐ[ν]
      fun r => ∑ i ∈Finset.range (n+1), f i r := by
    filter_upwards [N] with r R
    rw [Finset.sum_eq_single (releasedGridIndex n r)]
    · simp [f,releasedGridCell]
    · intro j _ J
      simp [f,releasedGridCell,Ne.symm J]
    · intro J
      exact False.elim (J (Finset.mem_range.2 (Nat.lt_succ_of_le (released_grid_index_le R))))
  rw [integral_congr_ae E,integral_finsetSum _ (fun i _=>T i)]
  refine Finset.sum_congr rfl fun i _=>?_
  unfold f
  rw [integral_indicator (C i),setIntegral_const,smul_eq_mul]

def releasedCompactedWeight (N : Measure ℝ) : Measure ℝ :=
  (N.withDensity (fun t=>ENNReal.ofReal ((1+t)⁻¹))).map (fun t=>t/(1+t))

private theorem released_compacted_consistent (N : Measure ℝ)
    (H : ∀ᵐ t ∂N, 0<t) (z : ℝ) (Z : 0<z) :
    (∫ t,z/(t+z) ∂N)=∫ r,releasedCompactTest z r ∂releasedCompactedWeight N := by
  have f : Measurable (fun t : ℝ=>t/(1+t)) := by fun_prop
  have g : Measurable (releasedCompactTest z) := by unfold releasedCompactTest releasedCompactD; fun_prop
  have D : Measurable (fun t : ℝ=>ENNReal.ofReal ((1+t)⁻¹)) := by fun_prop
  rw [releasedCompactedWeight,integral_map f.aemeasurable g.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul D (.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [H] with t T
  rw [ENNReal.toReal_ofReal (by positivity : 0≤(1+t)⁻¹),smul_eq_mul]
  have E : releasedCompactD z (t/(1+t))=(t+z)/(1+t) := by
    unfold releasedCompactD
    field_simp [show 1+t≠0 by positivity]
    ring
  rw [releasedCompactTest,E]
  field_simp [show 1+t≠0 by positivity,show t+z≠0 by positivity]

private theorem released_compacted_finite (N : Measure ℝ)
    (I : Integrable (fun t : ℝ => (1+t)⁻¹) N) (H : ∀ᵐ t ∂N,0<t) :
    IsFiniteMeasure (releasedCompactedWeight N) := by
  have h : ∀ᵐ t : ℝ ∂N, 0≤(1+t)⁻¹ := H.mono (fun _ H => by positivity)
  have C := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) h).2 I
  let _ := isFiniteMeasure_withDensity C
  unfold releasedCompactedWeight
  exact (N.withDensity (fun t=>ENNReal.ofReal ((1+t)⁻¹))).isFiniteMeasure_map _

private theorem released_compacted_support (N : Measure ℝ)
    (H : ∀ᵐ t ∂N,0<t) : ∀ᵐ r ∂releasedCompactedWeight N, r∈Icc (0:ℝ) 1 := by
  have f : Measurable (fun t : ℝ=>t/(1+t)) := by fun_prop
  rw [releasedCompactedWeight,ae_map_iff (p:=fun r=>r∈Icc (0:ℝ) 1) f.aemeasurable (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [H] with t T
  exact ⟨by positivity,(div_le_one (by positivity)).2 (by linarith)⟩

def releasedApproximatePole (n i : ℕ) : ℝ :=
  releasedGridPoint n i/(1-releasedGridPoint n i)
def releasedApproximateStrength (N : Measure ℝ) (n i : ℕ) : ℝ :=
  (releasedCompactedWeight N).real (releasedGridCell n i)/(1-releasedGridPoint n i)

/-- Approximate the exact continuum contribution to zD on [a,b] by
finite positive physical pole data with an explicit uniform error. -/
theorem released_actual_atomic_approximation (N : Measure ℝ)
    (I : Integrable (fun t : ℝ => (1+t)⁻¹) N) (H : ∀ᵐ t ∂N,0<t)
    (a b : ℝ) (A : 0<a) (n : ℕ) :
    (∀ i≤n,0<releasedApproximatePole n i ∧ 0≤releasedApproximateStrength N n i) ∧
      ∀ z∈Icc a b,
        |(∫ t,z/(t+z) ∂N)- (∑ i ∈ Finset.range (n+1),
          releasedApproximateStrength N n i*(z/(releasedApproximatePole n i+z)))| ≤
          (releasedCompactedWeight N).real univ*(b*(1+b)/(min a 1)^2)*(2/((n:ℝ)+1)) := by
  let ν := releasedCompactedWeight N
  let _ := released_compacted_finite N I H
  have S := released_compacted_support N H
  refine ⟨fun i hi=>?_,fun z Z=>?_⟩
  · have Q := released_grid_point_inside hi
    unfold releasedApproximatePole releasedApproximateStrength
    exact ⟨div_pos Q.1 (sub_pos.2 Q.2),div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 Q.2.le)⟩
  have Z0 := A.trans_le Z.1
  let e := min a 1
  have E : 0<e := lt_min A zero_lt_one
  let X (r : ℝ) := releasedCompactTest z r
  let Y (r : ℝ) := releasedCompactTest z (releasedGridPoint n (releasedGridIndex n r))
  have IX : Integrable X ν := by
    have XM : Measurable X := by unfold X releasedCompactTest releasedCompactD; fun_prop
    refine (integrable_const (z/e)).mono' XM.aestronglyMeasurable ?_
    filter_upwards [S] with r R
    have L := released_compact_den_lower A Z.1 R
    change ‖z/releasedCompactD z r‖≤_
    rw [Real.norm_eq_abs,abs_of_pos (div_pos Z0 (E.trans_le L))]
    exact div_le_div_of_nonneg_left Z0.le E L
  have MP : Measurable (releasedGridPoint n) := measurable_of_countable _
  have IY : Integrable Y ν := by
    have MX : Measurable X := by unfold X releasedCompactTest releasedCompactD; fun_prop
    refine (integrable_const (z/e)).mono'
      (MX.comp (MP.comp (released_grid_measurable n))).aestronglyMeasurable ?_
    filter_upwards [S] with r R
    have L := released_compact_den_lower A Z.1
      (Ioo_subset_Icc_self (released_grid_point_inside (released_grid_index_le (n:=n) R)))
    change ‖z/releasedCompactD z (releasedGridPoint n (releasedGridIndex n r))‖≤_
    rw [Real.norm_eq_abs,abs_of_pos (div_pos Z0 (E.trans_le L))]
    exact div_le_div_of_nonneg_left Z0.le E L
  have Q : (∫ r,Y r ∂ν)=∑ i ∈ Finset.range (n+1),
      releasedApproximateStrength N n i*(z/(releasedApproximatePole n i+z)) := by
    unfold Y
    rw [released_grid_quadrature ν S n]
    apply Finset.sum_congr rfl
    intro i hi
    have V := released_grid_point_inside (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
    have D := released_compact_den_lower A Z.1 (Ioo_subset_Icc_self V)
    have d0 := E.trans_le D
    unfold releasedCompactTest releasedApproximateStrength releasedApproximatePole
    have T : releasedGridPoint n i/(1-releasedGridPoint n i)+z =
        releasedCompactD z (releasedGridPoint n i)/(1-releasedGridPoint n i) := by
      unfold releasedCompactD
      field_simp [sub_ne_zero.2 V.2.ne']
      ring
    rw [T]
    field_simp [d0.ne',(sub_pos.2 V.2).ne']
    rfl
  rw [released_compacted_consistent N H z Z0,←Q]
  change |(∫ r,X r ∂ν)-∫ r,Y r ∂ν|≤_
  rw [←integral_sub IX IY,←Real.norm_eq_abs]
  have W : ∀ᵐ r ∂ν, ‖X r-Y r‖≤(b*(1+b)/(min a 1)^2)*(2/((n:ℝ)+1)) := by
    filter_upwards [S] with r R
    rw [Real.norm_eq_abs]
    exact (released_compact_test_lip A Z R (Ioo_subset_Icc_self (released_grid_point_inside (released_grid_index_le (n:=n) R)))).trans
      (mul_le_mul_of_nonneg_left
        (by rw [abs_sub_comm]; exact released_grid_error n R)
        (by positivity [A.trans_le (Z.1.trans Z.2)]))
  have L := norm_integral_le_of_norm_le_const W
  exact L.trans_eq (by unfold ν; ring)

/-- The original released law fixes its inverse's right-limit inertia F.
This uses the exact integrable z=1 reweighting and not a gap assumption. -/
theorem actual_released_inverse_static_limit (N : Measure ℝ) (F d : ℝ)
    (F0 : 0<F) (I : Integrable (fun t : ℝ => (1+t)⁻¹) N)
    (H : ∀ᵐ t ∂N,0<t) :
    Tendsto (fun z=>(F⁻¹+d*z+(∫ t,z/(t+z) ∂N))⁻¹) (𝓝[>] (0:ℝ)) (𝓝 F) := by
  let ν := releasedCompactedWeight N
  let _ : IsFiniteMeasure ν := released_compacted_finite N I H
  have g : Measurable (fun t : ℝ=>t/(1+t)) := by fun_prop
  have S : ∀ᵐ r ∂ν, r∈Ioo (0:ℝ) 1 := by
    unfold ν releasedCompactedWeight
    rw [ae_map_iff (p:=fun r=>r∈Ioo (0:ℝ) 1) g.aemeasurable
      (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [H] with t T
    exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith)⟩
  have L : Tendsto (fun z=>∫ r,releasedCompactTest z r ∂ν) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have D := tendsto_integral_filter_of_dominated_convergence (μ:=ν) (F:=releasedCompactTest)
      (f:=fun _ : ℝ=>0) (bound:=fun _=>1)
      (.of_forall (fun z=>(show Measurable (releasedCompactTest z) from by
        unfold releasedCompactTest releasedCompactD; fun_prop).aestronglyMeasurable))
      (by
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with z Z
        filter_upwards [S] with r R
        have P : 0<releasedCompactD z r := by
          unfold releasedCompactD; positivity [Z.1,R.1,(sub_pos.2 R.2)]
        have T : z≤releasedCompactD z r := by
          unfold releasedCompactD
          nlinarith [mul_nonneg R.1.le (sub_nonneg.2 Z.2)]
        unfold releasedCompactTest
        rw [Real.norm_eq_abs,abs_of_pos (div_pos Z.1 P)]
        exact (div_le_one P).2 T)
      (integrable_const _)
      (by
        filter_upwards [S] with r R
        have D : ContinuousAt (releasedCompactTest · r) 0 := by
          have Dc : Continuous (fun z : ℝ => releasedCompactD z r) :=
            (continuous_const.mul continuous_id).add continuous_const
          exact continuous_id.continuousAt.div Dc.continuousAt (by
            change (1-r)*(0:ℝ)+r≠0
            simpa only [mul_zero,zero_add] using R.1.ne')
        have Q : releasedCompactTest 0 r=0 := by simp [releasedCompactTest]
        simpa only [Q] using D.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    simpa only [integral_zero] using D
  have C : Tendsto (fun z=>∫ t,z/(t+z) ∂N) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z Z
    exact (released_compacted_consistent N H z Z).symm
  have t0 : Tendsto (fun z : ℝ=>z) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have V := ((t0.const_mul d).const_add F⁻¹).add C
  have U := V.inv₀ (by simpa using inv_ne_zero F0.ne')
  simpa only [mul_zero,add_zero,inv_inv] using U

#print axioms actual_released_inverse_static_limit
#print axioms released_actual_atomic_approximation
end
end SAQG.Full.Dynamics
