import Gravity.ReggePhysicalAdaptiveAssembly
import Gravity.ReggeChartShapeTransport

/-! Source §8.5 partition of unity. The discrete O(r²) error is
summed by nonnegative weights at the same physical hinge point.
The number of charts and their overlap do not appear in this bound.
Comparison of a chart's actual transported star scale is geometric. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Function
noncomputable section
set_option maxHeartbeats 1100000

theorem PhysicalDevelopedRegistry.transported_incident_scale_maximum {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (h : H) (Ψ : Coord→Coord) (K : ℝ) (hK : 0<K)
    (J : Fin (D.walk h).length→(Coord≃L[ℝ] Coord))
    (hJ : ∀ i,‖(J i : Coord→L[ℝ] Coord)‖≤K) :
    let S := fun i => (D.indexedIncidence h i).after.transportCell Ψ (J i) K hK (hJ i)
    (S (D.maxIncidentIndex h)).h=K*D.localHingeScale h ∧
      ∀ i,(S i).h≤K*D.localHingeScale h := by
  dsimp only
  refine ⟨rfl,?_⟩
  intro i
  change K*(D.indexedIncidence h i).after.h≤_
  exact mul_le_mul_of_nonneg_left (D.indexedAfter_size_le_hingeScale h i) hK.le

variable {Q T E H J : Type} [Fintype Q] [Fintype H] [Fintype J] [DecidableEq Q]
variable {cell : Q→SpacelikeCell4}

def PhysicalDevelopedRegistry.registeredSample (D : PhysicalDevelopedRegistry T H)
    (z : H→Ref 2) (h : H) : Coord :=
  (physicalAnchor D.A (D.ref h)).triangle.embed (z h)

/-- Post-localization remainder; `original h` is the actual intrinsic
density, and `linear j h` the independently computed flat linear
density in chart `j`, compared at the same physical point. There is no
requirement on charts of zero weight at the sample. -/
theorem physical_partition_weighted_remainder
    (D : PhysicalDevelopedRegistry T H) (M : MeshFaceIncidences Q T E cell D.A)
    (disjoint : Pairwise (Disjoint on fun q => interior (cell q).S.physicalSimplex))
    (C B F L r : ℝ) (hC : 0≤C) (hB : 0≤B) (hF : 0≤F) (hL : 0≤L)
    (shape : ∀ q,‖((cell q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (z : H→Ref 2) (φ : Coord→ℝ) (ρ : J→Coord→ℝ)
    (positive : ∀ j h,0≤ρ j (D.registeredSample z h))
    (partition : ∀ h,∑ j : J,ρ j (D.registeredSample z h)=1)
    (φbound : ∀ h,|φ (D.registeredSample z h)|≤F)
    (chartFactor : J→ℝ) (chartPositive : ∀ j,0≤chartFactor j)
    (chartUpper : ∀ j,chartFactor j≤L)
    (original : H→ℝ) (linear : J→H→ℝ)
    (localBound : ∀ j h,0<ρ j (D.registeredSample z h) →
      |original h-linear j h|≤B*r^2*(chartFactor j*D.localHingeScale h)^4) :
    |(∑ h : H,φ (D.registeredSample z h)*original h)-
      (∑ j : J,∑ h : H,ρ j (D.registeredSample z h)*φ (D.registeredSample z h)*linear j h)|≤
      (((B*F*L^4)*r^2)*physicalAdaptiveCountConstant C)*
        (volume : Measure Coord).real (⋃ q,(cell q).S.physicalSimplex) := by
  let x := D.registeredSample z
  let w := fun j h => ρ j (x h)
  let k := (B*F*L^4)*r^2
  have hk : 0≤k := by unfold k; positivity
  let e := fun h => ∑ j : J,w j h*φ (x h)*(original h-linear j h)
  have hEq : (∑ h : H,φ (x h)*original h)-
      (∑ j : J,∑ h : H,w j h*φ (x h)*linear j h) = ∑ h : H,e h := by
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun j h => w j h*φ (x h)*linear j h),
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    change φ (x h)*original h-(∑ j : J,w j h*φ (x h)*linear j h)=_
    have hs : (∑ j : J,w j h*φ (x h)*original h)=φ (x h)*original h := by
      rw [←Finset.sum_mul,←Finset.sum_mul,partition h,one_mul]
    rw [←hs,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hLocal (h : H) : |e h|≤k*(D.localHingeScale h)^4 := by
    let a := D.localHingeScale h
    have ha : 0≤a := (D.localHingeScale_pos h).le
    have hh (j : J) : |w j h*φ (x h)*(original h-linear j h)|≤w j h*(k*a^4) := by
      have hp : 0≤w j h := positive j h
      by_cases hz : w j h=0
      · simp [hz]
      have hpos := lt_of_le_of_ne hp (Ne.symm hz)
      have hP : (chartFactor j)^4≤L^4 := pow_le_pow_left₀ (chartPositive j) (chartUpper j) 4
      have hRem : |original h-linear j h|≤(B*r^2*L^4)*a^4 := by
        calc
          _≤B*r^2*(chartFactor j*a)^4 := localBound j h hpos
          _=(B*r^2*(chartFactor j)^4)*a^4 := by ring
          _≤_ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hP (by positivity)) (pow_nonneg ha _)
      rw [abs_mul,abs_mul,abs_of_nonneg hp]
      calc
        _≤(w j h*F)*((B*r^2*L^4)*a^4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (φbound h) hp) hRem (abs_nonneg _) (by positivity)
        _=_ := by unfold k; ring
    unfold e
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ j : J,w j h*(k*a^4) := Finset.sum_le_sum (fun j _ => hh j)
      _=k*a^4 := by rw [←Finset.sum_mul,partition h,one_mul]
  change |(∑ h : H,φ (x h)*original h)-∑ j : J,∑ h : H,w j h*φ (x h)*linear j h|≤_
  rw [hEq]
  have hk' : 0≤B*F*L^4 := by positivity
  have hpacked := physical_registered_adaptive_weighted_error D M disjoint C (B*F*L^4) r
    hC hk' shape e hLocal
  exact hpacked.trans_eq (by ring)

#print axioms PhysicalDevelopedRegistry.transported_incident_scale_maximum
#print axioms physical_partition_weighted_remainder
end
end SAQG.Sections.Gravity.ReggeInterpolation
