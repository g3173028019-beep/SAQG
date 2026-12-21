import Dynamics.ShearSpacelikeBounds
import Dynamics.ShearCommutingDensityMeasure
import Dynamics.ShearCommutingFirstMoment
import Dynamics.ShearCommutingMoments

/-! The §15.4 measured planar response on the true diagonal loaded
Hessian law: not just an abstract moment inequality. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem actual_commuting_spacelike_amplification (m : ι→ℝ)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ)
    (hm : ∀ i,δ≤m i) :
    let P := commutingPhysicalShear m M x a b δ hM.le hx hd hm
    let F := fun x => commutingGuideF m M x a b
    let L := -(deriv F x)/(6*F x)
    0<L ∧ (∀ z>0,1<F x*z/(z*P.response z) ∧ F x*z/(z*P.response z)<1+L*z) ∧
      1<F x*L⁻¹/(L⁻¹*P.response L⁻¹) ∧ F x*L⁻¹/(L⁻¹*P.response L⁻¹)<2 := by
  let P := commutingPhysicalShear m M x a b δ hM.le hx hd hm
  let F := fun x => commutingGuideF m M x a b
  let L := -(deriv F x)/(6*F x)
  have N : P.mu≠0 := by
    intro Z
    apply actual_full_commuting_first_moment_not_integrable m M x a b δ hM hx ha hb hd hm
    change Integrable (fun s : ℝ=>s) P.mu
    rw [Z]
    exact integrable_zero_measure
  have AC : P.mu≪(volume : Measure ℝ) := by
    change (commutingPhysicalShear m M x a b δ hM.le hx hd hm).mu≪_
    rw [actual_commuting_same_measure_density]
    exact withDensity_absolutelyContinuous _ _
  have B : P.mass=F x := commuting_physical_budget m M x a b δ hM.le hx hd hm
  have G := actual_commuting_gamma_absolute m M x a b δ hM.le hx hd hm
  change -P.inverseMoment 1/2=deriv F x/12 at G
  have E : P.inverseMoment 1/P.mass=L := by
    unfold L
    rw [B]
    have J : P.inverseMoment 1=-(deriv F x)/6 := by linarith
    rw [J,div_div]
  have L0 : 0<L := by
    rw [←E]
    exact (actual_positive_shear_spacelike_bracket P N AC 1 zero_lt_one).1
  have Q (z : ℝ) (Z : 0<z) :
      1<F x*z/(z*P.response z) ∧ F x*z/(z*P.response z)<1+L*z := by
    have G := (actual_positive_shear_spacelike_bracket P N AC z Z).2
    rw [E,B] at G
    have NN : P.response z≠0 := by intro n; norm_num [n] at G
    have J : F x*z/(z*P.response z)=F x/P.response z := by field_simp [Z.ne',NN]
    simpa only [J] using G
  have R := Q L⁻¹ (inv_pos.2 L0)
  rw [mul_inv_cancel₀ L0.ne'] at R
  norm_num at R
  exact ⟨L0,Q,R⟩

omit [Nonempty ι] in
/-- Once the original commuting spectrum exhausts the measured inertia,
every nonzero added positive finite channel (including a bare pair)
strictly violates that measured budget. -/
theorem actual_commuting_extra_positive_inertia_exceeds (m : ι→ℝ)
    (M x a b δ : ℝ) (hM : 0≤M) (hx : 0≤x) (hd : 0<δ) (hm : ∀ i,δ≤m i)
    (extra : Measure ℝ) [IsFiniteMeasure extra] (H : extra≠0) :
    commutingGuideF m M x a b <
      ((commutingPhysicalShear m M x a b δ hM hx hd hm).mu+extra).real univ := by
  let P := commutingPhysicalShear m M x a b δ hM hx hd hm
  let _ := P.finite
  have E : 0<extra.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.2 H).ne' (measure_ne_top _ _)
  rw [←commuting_physical_budget m M x a b δ hM hx hd hm]
  change (P.mu univ).toReal<((P.mu+extra) univ).toReal
  rw [add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact lt_add_of_pos_right _ E

#print axioms actual_commuting_extra_positive_inertia_exceeds
#print axioms actual_commuting_spacelike_amplification
end
end SAQG.Full.Dynamics
