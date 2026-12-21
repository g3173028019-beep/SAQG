import Dynamics.ShearCommutingExactEdge
import Dynamics.ShearCommutingFirstMoment
import Dynamics.ShearCommutingMeasuredAmplification
import Dynamics.MixedPairSign

/-! Actual diagonal positive-order clamped sign, including the true
basal gap before first absorption. The full K and not K/z is Herglotz. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 575000

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem actual_commuting_complex_sign_and_basal_analyticity (m : ι→ℝ)
    (M x a b δ : ℝ) (i₀ : ι) (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b)
    (D : 0<δ) (G : ∀ i,δ≤m i) (I : ∀ i,m i₀≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let K := pairResponseComplex P (32*Real.pi^2)
    K 0=0 ∧ (∀ z : ℂ,0<z.im → 0<(K z).im) ∧
      (∀ z : ℝ,-4*(m i₀+x)<z → z≠0 →
        K (z:ℂ)≠0 ∧ AnalyticAt ℂ (fun w=>(K w)⁻¹) (z:ℂ)) ∧
      (∀ z : ℝ,0≤z → K (z:ℂ)=(z*P.response z:ℝ)) := by
  intro P K
  have N : P.mu≠0 := by
    intro Z
    apply actual_full_commuting_first_moment_not_integrable m M x a b δ M0 X A B D G
    change Integrable (fun s : ℝ=>s) P.mu
    rw [Z]
    exact integrable_zero_measure
  have Q0 : 0<(32*Real.pi^2:ℝ) := by positivity
  refine ⟨by simp [K,pairResponseComplex],fun z Z=>?_,fun z Z Z₀=>?_,fun z _=>?_⟩
  · have H := pair_K_strict_im P _ Q0 N z Z.ne'
    exact (mul_pos_iff_of_pos_right Z).1 H
  · have B (s : ℝ) (S : s∈P.mu.support) : -z<s := by
      have LE := Measure.support_subset_of_isClosed (μ:=P.mu) isClosed_Ici
        (actual_commuting_exact_edge_ae m M x a b δ i₀ M0.le X D G I) S
      change 4*(m i₀+x)≤s at LE
      linarith
    refine ⟨?_,pair_inverse_analyticAt_below_support P _ Q0 N z Z₀ B⟩
    have ZD : (z:ℂ)∈pairComplexDomain P := by
      rintro ⟨s,S,E⟩
      have EX := congrArg Complex.re E
      change s = -z at EX
      exact (B s S).ne' EX
    change pairResponseComplex P (32*Real.pi^2) (z:ℂ)≠0
    rw [pairComplexFactor_decompose P _ _ ZD]
    refine mul_ne_zero (by exact_mod_cast Z₀) ?_
    intro Q
    have H := pair_factor_real_pos_below_support P _ Q0 N z B
    rw [Q,Complex.zero_re] at H
    exact lt_irrefl _ H
  · unfold K
    rw [pairResponseComplex_euclidean,div_self Q0.ne',mul_one]

/-- The source's polynomial through z² really vanishes at the stated
spurious pole, while the actual measured transfer is nonzero there. -/
theorem actual_commuting_only_truncation_pole (m : ι→ℝ) (M x a b δ : ℝ)
    (M0 : 0<M) (X : 0≤x) (A : 0<a) (B : 0<b) (D : 0<δ) (G : ∀ i,δ≤m i) :
    let P := commutingPhysicalShear m M x a b δ M0.le X D G
    let F := fun q=>commutingGuideF m M q a b
    let L := -(deriv F x)/(6*F x)
    let z := L⁻¹
    0<z ∧ F x*z+(deriv F x/6)*z^2=0 ∧ z*P.response z≠0 := by
  intro P F L z
  have T := actual_commuting_spacelike_amplification m M x a b δ M0 X A B D G
  have L0 : 0<L := T.1
  have Z0 : 0<z := inv_pos.2 L0
  have FN : F x≠0 := by
    intro E
    unfold L at L0
    rw [E,mul_zero,div_zero] at L0
    exact lt_irrefl _ L0
  have E : L*(6*F x)=-(deriv F x) :=
    (eq_div_iff (mul_ne_zero (by norm_num) FN)).1 rfl
  have D' : deriv F x/6=-(L*F x) := by linarith
  refine ⟨Z0,?_,?_⟩
  · rw [D',show F x*z+ -(L*F x)*z^2=F x*z*(1-L*z) by ring,
      show L*z=1 from mul_inv_cancel₀ L0.ne',sub_self,mul_zero]
  · intro E0
    have J : 1<F x*z/(z*P.response z) := T.2.2.1
    rw [E0,div_zero] at J
    linarith

#print axioms actual_commuting_complex_sign_and_basal_analyticity
#print axioms actual_commuting_only_truncation_pole
end
end SAQG.Full.Dynamics
