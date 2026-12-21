import Dynamics.ShearCommutingFirstMoment
import Dynamics.ShearCommutingLog
import Dynamics.ShearCommutingMoments
import Release.MeasuredInversion

/-! The original commuting diagonal law's released propagator.
The measure sent to the established positive inversion theorem is obtained
by an exact scaling of the same measured Hessian, and physical F is
then restored. Zero instantaneous compliance follows from the verified
actual logarithmic growth, not from a model choice. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 630000

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem actual_commuting_released_positive_no_compliance (m : ι→ℝ) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (HM : ∀ i,δ≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D HM
    let F := commutingGuideF m M x a b
    0<F ∧ ∃ N : Measure ℝ, (∀ᵐ s ∂N,4*δ≤s) ∧ ∀ z>0,
      Integrable (fun s : ℝ=>(s+z)⁻¹) N ∧
      (z*P.response z)⁻¹=(F*z)⁻¹+∫ s,(s+z)⁻¹ ∂N := by
  let P := commutingPhysicalShear m M x a b δ M0.le X D HM
  let F := commutingGuideF m M x a b
  let _ := P.finite
  have N : P.mu univ≠0 := by
    intro Z
    apply actual_full_commuting_first_moment_not_integrable m M x a b δ M0 X A B D HM
    change Integrable (fun s : ℝ => s) P.mu
    rw [Measure.measure_univ_eq_zero.1 Z]
    exact integrable_zero_measure
  have Ntop : P.mu univ≠∞ := measure_ne_top _ _
  let Q : PositiveShearMeasure :=
    { mu := (P.mu univ)⁻¹ • P.mu
      finite := by
        refine ⟨?_⟩
        rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel N Ntop]
        exact ENNReal.one_lt_top
      minGap := P.minGap
      gap_pos := P.gap_pos
      gap := Measure.ae_smul_measure P.gap _ }
  let _ : IsProbabilityMeasure Q.mu := by
    refine ⟨?_⟩
    change ((P.mu univ)⁻¹ • P.mu) univ=1
    rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel N Ntop]
  have V : P.mass=F := commuting_physical_budget m M x a b δ M0.le X D HM
  have F0 : 0<F := by
    rw [←V]
    exact ENNReal.toReal_pos N Ntop
  have G (z : ℝ) : F*z*Q.response z=z*P.response z := by
    have E : Q.response z=(P.mu.real univ)⁻¹*P.response z := by
      change (∫ s : ℝ,s/(s+z) ∂((P.mu univ)⁻¹ • P.mu))=_
      rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
      rfl
    rw [E]
    change F*z*(P.mass⁻¹*P.response z)=_
    rw [V]
    field_simp [F0.ne']
  obtain ⟨c,N,_,NG,NI,NC⟩ := SAQG.Release.MeasuredInversion.dynamics_shear_positive_inverse Q F F0
  have Z := actual_commuting_kernel_atTop m M x a b δ M0 X D HM A B
  have K : Tendsto (fun z=>F*z*Q.response z) atTop atTop :=
    Z.congr' (.of_forall fun z=>(G z).symm)
  have C := NC K
  refine ⟨F0,N,NG,fun z Z=>?_⟩
  have J := NI z Z
  change Integrable (fun y : ℝ => (y+z)⁻¹) N ∧
    (F*z*Q.response z)⁻¹=c+(F*z)⁻¹+∫ y,(y+z)⁻¹ ∂N at J
  rw [C,zero_add,G z] at J
  exact J

#print axioms actual_commuting_released_positive_no_compliance
end
end SAQG.Full.Dynamics
