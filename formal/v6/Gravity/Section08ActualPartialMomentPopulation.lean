import Gravity.Section08ActualPartialFrozenPopulation
import Gravity.Section08ActualRetainedPhysicalRemainder

/-! The metric and affine-residual controls of the original §8 Taylor
argument are straight integrals of the *same* actual recharted edge.
No fitted change of edge observations is supplied as a Taylor input. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Metric MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology Interval
noncomputable section
set_option maxHeartbeats 2900000

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

theorem actual_partial_normalized_straight_moment_bound
    (X : I→PlaneIncidence P) (a : ℝ) (ha : 0<a) (size : ∀ i,(X i).after.h≤a)
    (p : Coord→EdgeMetric Coord) (M : ℝ) (hM : 0≤M)
    (along : ∀ i j k t,t∈Icc (0:ℝ) 1→‖p ((X i).after.along j k t)‖≤M) :
    ‖normalizedPhysicalMomentDirection X a p‖≤M := by
  apply (pi_norm_le_iff_of_nonneg hM).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hM).2
  intro j
  apply (pi_norm_le_iff_of_nonneg hM).2
  intro k
  let S := (X i).after
  let e := S.vertex k-S.vertex j
  have hE := (S.side_length_le j k).trans (size i)
  have h (t : ℝ) (ht : t∈uIoc (0:ℝ) 1) : ‖p (S.along j k t) e e‖≤M*a^2 := by
    have tI : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
    let v := p (S.along j k t)
    have E : ‖v e‖≤M*a := (v.le_opNorm e).trans (mul_le_mul (along i j k t tI) hE (norm_nonneg _) hM)
    exact (((v e).le_opNorm e).trans (mul_le_mul E hE (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have U := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun t=>p (S.along j k t) e e) h
  have E : ‖physicalMoment S p j k‖≤M*a^2 := by
    simpa [physicalMoment,e] using U
  change ‖(a^2)⁻¹*physicalMoment S p j k‖≤M
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤(a^2)⁻¹)]
  exact (mul_le_mul_of_nonneg_left E (by positivity)).trans_eq (by field_simp [ha.ne'])

theorem actual_partial_normalized_affine_tail
    (X : I→PlaneIncidence P) (a : ℝ) (ha : 0<a) (size : ∀ i,(X i).after.h≤a)
    (g : Coord→EdgeMetric Coord) (cg : Continuous g) (c : Coord) (K : ℝ) (hK : 0≤K)
    (along : ∀ i j k t,t∈Icc (0:ℝ) 1→‖affineTaylorResidual g c ((X i).after.along j k t)‖≤K*a^2) :
    ‖normalizedPhysicalMomentDirection X a (fun y=>g y-g c)-
      normalizedPhysicalMomentDirection X a (actualAffineStrain 0 (fderiv ℝ g c) c)‖≤K*a^2 := by
  let B := fderiv ℝ g c
  let q := fun y=>g y-g c
  let p := actualAffineStrain 0 B c
  have Z : p=(fun y=>B (y-c)) := by
    funext y
    change (0:EdgeMetric Coord)+B (y-c)=_
    exact zero_add (B (y-c))
  have cp : Continuous p := by rw [Z]; exact B.continuous.comp (continuous_id.sub continuous_const)
  have cq : Continuous q := by
    have htrans : LipschitzWith 1 (fun k : EdgeMetric Coord=>k-g c) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
      have h : (x-g c)-(y-g c)=x-y := by abel
      rw [h]
    exact htrans.continuous.comp cg
  have E : (fun y=>q y-p y)=affineTaylorResidual g c := by
    funext y
    rw [show q y=g y-g c from rfl,show p y=B (y-c) from congrFun Z y]
    change g y-g c-B (y-c)=g y-(g c+B (y-c))
    abel
  have lin : normalizedPhysicalMomentDirection X a q-normalizedPhysicalMomentDirection X a p=
      normalizedPhysicalMomentDirection X a (fun y=>q y-p y) := by
    funext i j k
    let S := (X i).after
    change (a^2)⁻¹*physicalMoment S q j k-(a^2)⁻¹*physicalMoment S p j k=_
    have h := affineCell_moment_sub S q p cq cp j k
    change _=(a^2)⁻¹*physicalMoment S (fun y=>q y-p y) j k
    simp only [physicalMoment_normalize,h,mul_sub]
  change ‖normalizedPhysicalMomentDirection X a q-normalizedPhysicalMomentDirection X a p‖≤_
  rw [lin,E]
  exact actual_partial_normalized_straight_moment_bound X a ha size _ (K*a^2) (by positivity) along

theorem actual_partial_normalized_original_increment
    (X : I→PlaneIncidence P) (a r Geo Step : ℝ) (ha : 0<a) (hr : 0≤r)
    (hGeo : 0≤Geo) (hStep : 0≤Step) (ar : a≤r) (r₁ : r≤1)
    (size : ∀ i,(X i).after.h≤a) (g : Coord→EdgeMetric Coord) (c : Coord)
    (l : I→EdgeData)
    (along : ∀ i j k t,t∈Icc (0:ℝ) 1→‖g ((X i).after.along j k t)-g c‖≤Step*a*r)
    (path : ‖l-normalizedConstantMetricData X a (g c)-normalizedPhysicalMomentDirection X a (fun y=>g y-g c)‖≤Geo*a^2*r^2) :
    ‖l-normalizedConstantMetricData X a (g c)‖≤(Geo+Step)*a*r := by
  let M := normalizedPhysicalMomentDirection X a (fun y=>g y-g c)
  have E : l-normalizedConstantMetricData X a (g c)=(l-normalizedConstantMetricData X a (g c)-M)+M := by abel
  have W := actual_partial_normalized_straight_moment_bound X a ha size (fun y=>g y-g c) (Step*a*r) (by positivity) along
  have hsmall : a*r≤1 :=
    (mul_le_mul_of_nonneg_right ar hr).trans (by nlinarith only [pow_le_pow_left₀ hr r₁ 2])
  have H : Geo*a^2*r^2≤Geo*a*r := by
    have T := mul_le_mul_of_nonneg_left hsmall (by positivity : 0≤Geo*a*r)
    nlinarith only [T]
  rw [E]
  exact ((norm_add_le _ _).trans (add_le_add (path.trans H) W)).trans_eq (by ring)

#print axioms actual_partial_normalized_straight_moment_bound
#print axioms actual_partial_normalized_affine_tail
#print axioms actual_partial_normalized_original_increment
end
end SAQG.Sections.Gravity.ReggeInterpolation
