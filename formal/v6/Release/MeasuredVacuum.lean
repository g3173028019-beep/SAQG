import Release.MixedKernelLog
import Release.MixedInverse
import Release.FourDimensional

/-! Substitution of the actual Euclidean matched mixed kernel into the
canonical four-dimensional determinant comparison. The independent
channel-strength tail is kept as a hypothesis. -/
namespace SAQG.Release.MeasuredVacuum
open MeasureTheory Set Filter SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.SpectralMass SAQG.Release.RecordResolvent SAQG.Release.FourDimensional
open scoped Topology
noncomputable section

/-- A measurable extension of the physical spacelike kernel. The vacuum
comparison only evaluates this expression at positive squared momentum. -/
def measurablePairExtension (P : PositiveShearMeasure) (M z : ℝ) : ℝ :=
  z*(M/(32*Real.pi^2))*P.response z

theorem pairExtension_measurable (P : PositiveShearMeasure) (M : ℝ) :
    Measurable (measurablePairExtension P M) := by
  have hi : Measurable (fun r : ℝ×ℝ => r.2/(r.2+r.1)) := by fun_prop
  have hfin := P.finite
  have hF : Measurable (fun z : ℝ => ∫ y : ℝ, y/(y+z) ∂P.mu) :=
    (hi.stronglyMeasurable.integral_prod_right' (ν:=P.mu)).measurable
  unfold measurablePairExtension PositiveShearMeasure.response
  exact (measurable_id.mul measurable_const).mul hF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem physical_pair_log_coordinate (S : SpectralPort ι) (M x a b δ m : ℝ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hm : 0 < m) :
    Tendsto (fun t : ℝ => pairKernelZ S.dynamics M x a b (m*Real.exp t)/t) atTop
      (𝓝 (M*a*b/(16*Real.pi^2))) := by
  have ht := (MixedKernelLog.physical_pair_log_coefficient_scaled S M x a b δ m
    hM hx ha hb hd hg hm).comp (Real.tendsto_exp_atTop.const_mul_atTop hm)
  apply ht.congr
  intro t
  simp [mul_div_cancel_left₀ _ hm.ne']

/-- Genuine four-dimensional nonabsolute integrability for the canonical
candidate and the literal measured K. Record and channel-strength
hypotheses belong to the determinant candidate, not to spectral inversion. -/
theorem physical_pair_vacuum_4d (S : SpectralPort ι) (M x a b δ m : ℝ)
    (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) (hm : 0 < m)
    (ν : Measure ℝ) (ρ c : ℝ → ℝ) (χ cInf M_rescaled η τ q : ℝ)
    (hχ : 0 < χ) (hκ : 0 < 1-χ*B₀ ρ)
    (hcInf : 0 < cInf) (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0 ≤ ρ s)
    (hρI : IntegrableOn ρ (Ici 0)) (hcM : Measurable c)
    (hc : Tendsto c atTop (𝓝 cInf))
    (hτ : 0 ≤ τ) (hν : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν) (hq : 0 ≤ q) :
    let K := pairKernelZ S.dynamics M x a b
    let F := MixedInverse.physicalInertia (mixedExposureShearMeasure S x a b δ hx hd hg) M
    (∀ t>0, |Vacuum.profileCoefficient c K m F t| ≤ M_rescaled) →
    (∀ s>m, ρ s = c s*(K s/(F*s))^2) →
    let D := fun z : ℝ => (1+(offset ν η τ z-χ*z)*V ρ z)/(1-χ*B₀ ρ)
    ¬ IntegrableOn (fun p : Momentum => Real.log (D (‖p‖^2))) {p | q < ‖p‖^2} := by
  intro K F hbound hTail
  have hphys := MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hd hg
  have hF : 0 < F := hphys.1
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  let K₀ := measurablePairExtension P M
  have hEq (z : ℝ) (hz : 0 ≤ z) : K z = K₀ z :=
    pairKernel_single_shear_measure S M x a b δ z hx hd hg hz
  have hCoord := physical_pair_log_coordinate S M x a b δ m hM.le hx ha.le hb.le hd hg hm
  have hK : Tendsto (fun t : ℝ => K₀ (m*Real.exp t)/t) atTop
      (𝓝 (M*a*b/(16*Real.pi^2))) :=
    hCoord.congr (fun t => by rw [← hEq _ (by positivity)])
  have hA t (ht : 0 < t) : |Vacuum.profileCoefficient c K₀ m F t| ≤ M_rescaled := by
    unfold Vacuum.profileCoefficient
    rw [← hEq _ (by positivity)]
    exact hbound t ht
  have hT s (hs : m < s) : ρ s = c s*(K₀ s/(F*s))^2 := by
    rw [← hEq _ (hm.le.trans hs.le)]
    exact hTail s hs
  exact canonical_vacuum_4d ν ρ c K₀ m F χ (M*a*b/(16*Real.pi^2)) cInf M_rescaled η τ q
    hm hF hχ hκ hcInf (by positivity) hmρ hρ hρI hcM
    (pairExtension_measurable P M) hK hc hA hT hτ hν hq

#print axioms pairExtension_measurable
#print axioms physical_pair_log_coordinate
#print axioms physical_pair_vacuum_4d

end
end SAQG.Release.MeasuredVacuum
