import Quantum.MicroscopicHeat
import Mathlib.Analysis.SpecialFunctions.Exp

/-! §5.7: actual scalar-only rescaling of the four flat heat channels
with a simple body pole, cubic remainder, and nonzero Gaussian UV residue. -/
noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology
namespace SAQG.Quantum.Section05
open SAQG.Quantum.MicroscopicHeat

def rigidFourScalarHeat (m a b t : ℝ) : ℝ :=
  Real.exp (-m*t)-Real.exp (-(m+a)*t)-Real.exp (-(m+b)*t)+Real.exp (-(m+a+b)*t)

def rescaledFourScalarHeatDelta (m a b ε t : ℝ) : ℝ :=
  4*(rigidFourScalarHeat m ((1+ε)*a) ((1+ε)*b) t-rigidFourScalarHeat m a b t)

def scalarMismatchResidue (a b ε : ℝ) : ℝ :=
  4*((1+ε)^2-1)*a*b

private theorem exp_cubic_bound (q : ℝ) :
    (fun t=> Real.exp (q*t)-(1+q*t+(q*t)^2/2)) =O[𝓝 (0:ℝ)] (fun t=>t^3) := by
  have T : Tendsto (fun t : ℝ=>q*t) (𝓝 0) (𝓝 0) := by
    have H : Continuous (fun t : ℝ=>q*t) := by fun_prop
    simpa only [mul_zero] using (H.continuousAt (x:=(0:ℝ))).tendsto
  have H := (Real.exp_sub_sum_range_isBigO_pow 3).comp_tendsto T
  simp only [Function.comp_def,Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial,
    pow_zero,pow_one,Nat.cast_succ,Nat.cast_zero,div_one,zero_add] at H
  have K : (fun t : ℝ=>(q*t)^3) =O[𝓝 (0:ℝ)] (fun t=>t^3) := by
    simpa only [mul_pow] using isBigO_const_mul_self (q^3) (fun t : ℝ=>t^3) (𝓝 0)
  convert H.trans K using 1
  funext t
  ring

theorem rigid_four_scalar_heat_cubic (m a b : ℝ) :
    (fun t=>rigidFourScalarHeat m a b t-a*b*t^2) =O[𝓝 (0:ℝ)] (fun t=>t^3) := by
  have H := (((exp_cubic_bound (-m)).sub (exp_cubic_bound (-(m+a)))).sub
    (exp_cubic_bound (-(m+b)))).add (exp_cubic_bound (-(m+a+b)))
  convert H using 1
  funext t
  simp only [rigidFourScalarHeat]
  ring

theorem actual_scalar_mismatch_heat_O3 (m a b ε : ℝ) :
    (fun t=>rescaledFourScalarHeatDelta m a b ε t-scalarMismatchResidue a b ε*t^2)
      =O[𝓝 (0:ℝ)] (fun t=>t^3) := by
  have H := ((rigid_four_scalar_heat_cubic m ((1+ε)*a) ((1+ε)*b)).sub
    (rigid_four_scalar_heat_cubic m a b)).const_mul_left 4
  convert H using 1
  funext t
  simp only [rescaledFourScalarHeatDelta,scalarMismatchResidue]
  ring

theorem actual_scalar_mismatch_heat_exact_lead (m a b ε : ℝ) :
    Tendsto (fun t=>rescaledFourScalarHeatDelta m a b ε t/t^2) (𝓝[>] 0)
      (𝓝 (scalarMismatchResidue a b ε)) := by
  let c := scalarMismatchResidue a b ε
  let R := fun t=>rescaledFourScalarHeatDelta m a b ε t-c*t^2
  have E : R =o[𝓝 (0:ℝ)] (fun t=>t^2) :=
    (actual_scalar_mismatch_heat_O3 m a b ε).trans_isLittleO (isLittleO_pow_pow (by decide : 2<3))
  have H₀ : Tendsto (fun t=>R t/t^2) (𝓝[>] 0) (𝓝 0) :=
    E.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have H := H₀.const_add c
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  dsimp [R]
  field_simp [ht'.ne']
  ring

def actualScalarMismatchFlatDensity (m a b ε t : ℝ) : ℝ :=
  rescaledFourScalarHeatDelta m a b ε t *
    (((∫ k : Momentum4, Real.exp (-t*radiusSq4 k))/(2*Real.pi)^4)/t)

theorem actual_scalar_mismatch_flat_log_residue (m a b ε : ℝ) :
    Tendsto (fun t=>t*actualScalarMismatchFlatDensity m a b ε t) (𝓝[>] 0)
      (𝓝 (scalarMismatchResidue a b ε/(16*Real.pi^2))) := by
  refine ((actual_scalar_mismatch_heat_exact_lead m a b ε).div_const (16*Real.pi^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  unfold actualScalarMismatchFlatDensity
  rw [gaussian4_heat_measure t ht']
  field_simp [ht'.ne',Real.pi_ne_zero]

theorem actual_scalar_mismatch_UV_not_integrable (m a b ε r : ℝ) (ha : 0<a) (hb : 0<b)
    (hε : (1+ε)^2≠1) (hr : 0<r) :
    ¬ IntegrableOn (actualScalarMismatchFlatDensity m a b ε) (Ioo 0 r) := by
  have N : scalarMismatchResidue a b ε≠0 := by
    unfold scalarMismatchResidue
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hε)) ha.ne') hb.ne'
  exact nonintegrable_of_log_residue _ _ _ (div_ne_zero N (by positivity)) hr
    (actual_scalar_mismatch_flat_log_residue m a b ε)

#print axioms actual_scalar_mismatch_heat_O3
#print axioms actual_scalar_mismatch_heat_exact_lead
#print axioms actual_scalar_mismatch_flat_log_residue
#print axioms actual_scalar_mismatch_UV_not_integrable
end SAQG.Quantum.Section05
