import Dynamics.PairDensity

/-! §16 pole:measure, the actual single collective mass-square y.
The reused equal-mass Jacobian here is a one-gap identity with W=1,
not the unequal constituent cut of §17. -/
namespace SAQG.Full.Dynamics.Section16PoleDensity
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 900000

def collectiveSingleLaw (y : ℝ) : Measure ℝ :=
  (parameterMeasure.withDensity (fun _ => ENNReal.ofReal (y⁻¹))).map
    (fun u=> y/parameterFraction u)

theorem collective_single_law_as_equal_pair (y : ℝ) (hy : 0<y) :
    collectiveSingleLaw y = pairSpectrumMeasure (Real.sqrt y) (Real.sqrt y) 1 := by
  have hY : (Real.sqrt y)^2=y := Real.sq_sqrt hy.le
  have hP (u : ℝ) : pairParameter (Real.sqrt y) (Real.sqrt y) u=y := by
    rw [pairParameter,hY]
    unfold mix
    ring
  unfold collectiveSingleLaw pairSpectrumMeasure pairParameterMass
  have hF : (fun u : ℝ=>y/parameterFraction u)=pairPole (Real.sqrt y) (Real.sqrt y) := by
    funext u
    rw [pairPole,hP]
  rw [hF]
  congr 1
  unfold pairWeightDensity
  simp only [hP,one_div]

theorem collective_single_law_density (y : ℝ) (hy : 0<y) :
    collectiveSingleLaw y =
      (volume.restrict (Ioi (4*y))).withDensity
        (fun s=>2*oneBranchPairDensity (Real.sqrt y) (Real.sqrt y) 1 s) := by
  rw [collective_single_law_as_equal_pair y hy,
    pair_spectrum_density _ _ _ (Real.sqrt_pos.2 hy) (Real.sqrt_pos.2 hy)]
  have h : (Real.sqrt y+Real.sqrt y)^2=4*y := by
    nlinarith [Real.sq_sqrt hy.le]
  rw [h]

/-- The original absorption numerator of one collective gap, with
the paper’s downstream C_M multiplier factored out. -/
theorem collective_single_absorption (y s : ℝ) (hy : 0<y) (hs : 4*y<s) :
    2*Real.pi*s^2*(2*oneBranchPairDensity (Real.sqrt y) (Real.sqrt y) 1 s).toReal =
      (4*Real.pi)/(Real.sqrt (1-4*y/s)) := by
  have hs0 : 0<s := by linarith
  have h4 : (Real.sqrt y+Real.sqrt y)^2=4*y := by
    nlinarith [Real.sq_sqrt hy.le]
  have hDisc : pairDiscriminant (Real.sqrt y) (Real.sqrt y) s =
      s^2*(1-4*y/s) := by
    rw [pairDiscriminant,h4,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero]
    field_simp [hs0.ne']
  have hArg : 0<1-4*y/s := sub_pos.mpr ((div_lt_iff₀ hs0).2 (by simpa using hs))
  rw [clamped_pair_density _ _ _ _ (Real.sqrt_pos.2 hy) (Real.sqrt_pos.2 hy)
      (by norm_num) (h4.symm ▸ hs),hDisc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs0.le]
  field_simp [hs0.ne',(Real.sqrt_pos.2 hArg).ne']

#print axioms collective_single_law_density
#print axioms collective_single_absorption
end
end SAQG.Full.Dynamics.Section16PoleDensity
