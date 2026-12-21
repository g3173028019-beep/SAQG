import Gravity.ReggePhysicalWeakLimit

/-! Replace each actual proper-triangle integral by a test value at a
registered point of that triangle. True diameter and area estimates
come from its physical chart tangent; a bounded shape family with
quadratic defect and fourth-order incidence count incurs O(a). -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

def flatPairContinuous : Coord →L[ℝ] Coord →L[ℝ] ℝ :=
  ((LinearMap.toContinuousLinearMap.toLinearMap :
    (Coord →ₗ[ℝ] ℝ) →ₗ[ℝ] (Coord →L[ℝ] ℝ)).comp flatPair).toContinuousLinearMap

theorem flatPair_bound (x y : Coord) :
    |flatPair x y|≤‖flatPairContinuous‖*‖x‖*‖y‖ := by
  change ‖flatPairContinuous x y‖≤_
  exact ((flatPairContinuous x).le_opNorm y).trans (mul_le_mul_of_nonneg_right
    (flatPairContinuous.le_opNorm x) (norm_nonneg _))

def ProperParam.properArea (P : ProperParam 2) : ℝ :=
  P.density*(volume : Measure (Ref 2)).real (solid 2)

theorem ProperParam.properArea_nonnegative (P : ProperParam 2) : 0≤P.properArea :=
  mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg

theorem ProperParam.properArea_is_measure (P : ProperParam 2) :
    (∫ _, (1:ℝ) ∂P.measure)=P.properArea := by
  rw [P.integral_measure _ measurable_const]
  simp [ProperParam.testedArea,ProperParam.properArea,setIntegral_const]

theorem refAxis_norm_le_one {n : ℕ} (i : Fin n) : ‖refAxis i‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  unfold refAxis
  split <;> norm_num

theorem ProperParam.gram_bound (P : ProperParam 2) (i j : Fin 2) :
    |P.gram i j|≤‖flatPairContinuous‖*‖P.tangent‖^2 := by
  rw [P.gram_apply,←flatPair_apply]
  have hu (k : Fin 2) : ‖P.tangent (refAxis k)‖≤‖P.tangent‖ := by
    have hmul := mul_le_mul_of_nonneg_left (refAxis_norm_le_one k) (norm_nonneg P.tangent)
    exact (P.tangent.le_opNorm _).trans (by simpa only [mul_one] using hmul)
  have h0 : 0≤‖flatPairContinuous‖*‖P.tangent‖ := by positivity
  calc
    _ ≤ ‖flatPairContinuous‖*‖P.tangent (refAxis i)‖*‖P.tangent (refAxis j)‖ :=
      flatPair_bound _ _
    _ ≤ _ := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul (hu i) (hu j)
        (norm_nonneg (P.tangent (refAxis j))) (norm_nonneg P.tangent)) (norm_nonneg flatPairContinuous)
      simpa only [pow_two,mul_assoc] using hmul

theorem ProperParam.area_tangent_bound (P : ProperParam 2) :
    P.properArea≤(‖flatPairContinuous‖*‖P.tangent‖^2)*
      (volume : Measure (Ref 2)).real (solid 2) := by
  let B := ‖flatPairContinuous‖*‖P.tangent‖^2
  have hB : 0≤B := by positivity
  have he : P.gram 0 1=P.gram 1 0 := by
    rw [P.gram_apply,P.gram_apply,←flatPair_apply,←flatPair_apply,flatPair_comm]
  have hd : P.gram.det≤B^2 := by
    rw [Matrix.det_fin_two,he]
    have hn := sq_nonneg (P.gram 1 0)
    have hle := le_abs_self (P.gram 0 0 * P.gram 1 1)
    rw [abs_mul] at hle
    have hB' := mul_le_mul (P.gram_bound 0 0) (P.gram_bound 1 1) (abs_nonneg _) hB
    change |P.gram 0 0| * |P.gram 1 1| ≤ B*B at hB'
    nlinarith
  have hs := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq hB] at hs
  exact mul_le_mul_of_nonneg_right hs ENNReal.toReal_nonneg

theorem coordinate_le_one_of_mem_solid {n : ℕ} {x : Ref n} (h : x∈solid n) (i : Fin n) :
    x i≤1 := (Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2

theorem solid_norm_sub_le_one {n : ℕ} {x y : Ref n} (hx : x∈solid n) (hy : y∈solid n) :
    ‖x-y‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change |x i-y i|≤1
  exact abs_le.mpr ⟨by linarith [hx.1 i,coordinate_le_one_of_mem_solid hy i],
    by linarith [hy.1 i,coordinate_le_one_of_mem_solid hx i]⟩

theorem ProperParam.sampled_distance (P : ProperParam 2) {y z : Ref 2}
    (hy : y∈solid 2) (hz : z∈solid 2) : ‖P.embed y-P.embed z‖≤‖P.tangent‖ := by
  have he : P.embed y-P.embed z=P.tangent (y-z) := by simp [ProperParam.embed,map_sub]
  rw [he]
  have hmul := mul_le_mul_of_nonneg_left (solid_norm_sub_le_one hy hz) (norm_nonneg P.tangent)
  exact (P.tangent.le_opNorm _).trans (by simpa only [mul_one] using hmul)

theorem ProperParam.sample_error (P : ProperParam 2) (φ : Coord → ℝ) (hφ : Continuous φ)
    (z : Ref 2) (hz : z∈solid 2) (L : ℝ) (hL : 0≤L)
    (lip : ∀ x y, |φ x-φ y|≤L*‖x-y‖) :
    |(∫ x, φ x ∂P.measure)-φ (P.embed z)*P.properArea|≤(L*‖P.tangent‖)*P.properArea := by
  let f := fun y : Ref 2 => φ (P.embed y)-φ (P.embed z)
  have hc : IntegrableOn (fun y => φ (P.embed y)) (solid 2) volume :=
    (hφ.comp P.embed_continuous).continuousOn.integrableOn_compact (solid_compact 2)
  have hconst : IntegrableOn (fun _ : Ref 2 => φ (P.embed z)) (solid 2) volume :=
    integrableOn_const (solid_compact 2).measure_ne_top
  have hi :
      (∫ x, φ x ∂P.measure)-φ (P.embed z)*P.properArea=
        P.density*(∫ y in solid 2,f y) := by
    rw [P.integral_measure _ hφ.measurable,ProperParam.testedArea,ProperParam.properArea]
    have he : (∫ y in solid 2,f y)=
        (∫ y in solid 2,φ (P.embed y))-(∫ _ in solid 2,φ (P.embed z)) := integral_sub hc hconst
    rw [he,setIntegral_const,smul_eq_mul]
    ring
  have hN : ‖∫ y in solid 2,f y‖≤
      (L*‖P.tangent‖)*(volume : Measure (Ref 2)).real (solid 2) :=
    norm_setIntegral_le_of_norm_le_const (solid_compact 2).measure_lt_top
      (fun y hy => (lip (P.embed y) (P.embed z)).trans
        (mul_le_mul_of_nonneg_left (P.sampled_distance hy hz) hL))
  have hP : 0≤P.density := Real.sqrt_nonneg _
  rw [hi,abs_mul,abs_of_nonneg hP,←Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hN hP).trans_eq (by unfold ProperParam.properArea; ring)

variable {Q T E H : ℕ→Type}

def PhysicalFiniteRefinement.sampledLinearHingeSum [∀ n,Fintype (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ)
    (z : ∀ n,H n→Ref 2) (n : ℕ) : ℝ :=
  ∑ h : H n, let P := (physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle
    2*(R.registry n).defect p h*φ (P.embed (z n h))*P.properArea

theorem physical_sampled_hinge_error [∀ n,Fintype (H n)]
    (R : PhysicalFiniteRefinement Q T E H) (p : Coord → EdgeMetric Coord) (φ : Coord → ℝ)
    (hφ : Continuous φ) (z : ∀ n,H n→Ref 2) (L B K Count : ℝ)
    (hL : 0≤L) (hB : 0≤B) (hK : 0≤K)
    (lip : ∀ x y, |φ x-φ y|≤L*‖x-y‖)
    (a : ℕ→ℝ) (ha : ∀ n, 0≤a n)
    (sample_in_triangle : ∀ n h, z n h∈solid 2)
    (tangent_size : ∀ n h,
      ‖(physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.tangent‖≤B*a n)
    (defect_size : ∀ n h, |(R.registry n).defect p h|≤K*(a n)^2)
    (count : ∀ n, ((Fintype.card (H n) : ℕ):ℝ)*(a n)^4≤Count) (n : ℕ) :
    |R.sampledLinearHingeSum p φ z n-R.testedLinearHingeSum p φ n|≤
      (2*K*L*B*(‖flatPairContinuous‖*B^2*(volume : Measure (Ref 2)).real (solid 2))*Count)*a n := by
  have han := ha n
  let V := (volume : Measure (Ref 2)).real (solid 2)
  let Rho := ‖flatPairContinuous‖*B^2*V
  have hRho : 0≤Rho := by
    dsimp [Rho,V]
    positivity
  have hQ (h : H n) :
      |(let P := (physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle
        2*(R.registry n).defect p h*φ (P.embed (z n h))*P.properArea)-
        2*(R.registry n).defect p h*(∫ x, φ x ∂
          (physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle.measure)|≤
        (2*K*L*B*Rho)*(a n)^5 := by
    let P := (physicalAnchor (R.registry n).A ((R.registry n).ref h)).triangle
    let e := (R.registry n).defect p h
    have hT : ‖P.tangent‖≤B*a n := tangent_size n h
    have hArea : P.properArea≤Rho*(a n)^2 := by
      calc
        _ ≤ (‖flatPairContinuous‖*‖P.tangent‖^2)*V := P.area_tangent_bound
        _ ≤ (‖flatPairContinuous‖*(B*a n)^2)*V := by
          gcongr
        _ = _ := by unfold Rho; ring
    have hInt := P.sample_error φ hφ (z n h) (sample_in_triangle n h) L hL lip
    have hDiff :
        |φ (P.embed (z n h))*P.properArea-(∫ x,φ x ∂P.measure)|≤(L*B*a n)*(Rho*(a n)^2) := by
      rw [abs_sub_comm]
      exact hInt.trans (mul_le_mul (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hT hL) hArea
        P.properArea_nonnegative (by positivity))
    change |2*e*φ (P.embed (z n h))*P.properArea-2*e*(∫ x,φ x ∂P.measure)|≤_
    rw [show 2*e*φ (P.embed (z n h))*P.properArea-2*e*(∫ x,φ x ∂P.measure)=
      2*(e*(φ (P.embed (z n h))*P.properArea-(∫ x,φ x ∂P.measure))) by ring,abs_mul,abs_mul]
    rw [abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    calc
      _ ≤ 2*((K*(a n)^2)*((L*B*a n)*(Rho*(a n)^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (defect_size n h) hDiff (abs_nonneg _) (by positivity))
          (by norm_num)
      _ = _ := by ring
  unfold PhysicalFiniteRefinement.sampledLinearHingeSum PhysicalFiniteRefinement.testedLinearHingeSum
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : H n, (2*K*L*B*Rho)*(a n)^5 := Finset.sum_le_sum fun h _ => hQ h
    _ = (((Fintype.card (H n) : ℕ):ℝ)*(a n)^4)*((2*K*L*B*Rho)*a n) := by
      simp [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ Count*((2*K*L*B*Rho)*a n) := mul_le_mul_of_nonneg_right (count n) (by positivity)
    _ = _ := by unfold Rho V; ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
