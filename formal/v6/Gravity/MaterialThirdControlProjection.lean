import Gravity.MaterialGramProjectionAnalytic

/-! The third source control is the metric-kernel projection of the
compensated H₀ seed followed by removal of both registered readings.
It is analytic on the actual nonsingular branch. -/
open Matrix
open scoped Matrix
namespace SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section

def correctedThirdControl (A : GramBlock) (K : GramControls)
    (B : RegisterBlock) (S : SeedColumns) (H₀ : Matrix (Fin 13) (Fin 1) ℝ) :
    Matrix (Fin 13) (Fin 1) ℝ :=
  let H := metricKernel A K*H₀
  H-correctedKernelPair A K B S*(B*H)

theorem corrected_third_has_zero_readings (A : GramBlock) (K : GramControls)
    (B : RegisterBlock) (S : SeedColumns) (H₀ : Matrix (Fin 13) (Fin 1) ℝ)
    (hA : (A*K).det≠0) (hB : (seedReadings A K B S).det≠0) :
    A*correctedThirdControl A K B S H₀=0 ∧
      B*correctedThirdControl A K B S H₀=0 := by
  obtain ⟨heA,heB⟩ := corrected_pair_solves_actual_rows A K B S hA hB
  unfold correctedThirdControl
  dsimp only
  constructor
  · rw [Matrix.mul_sub,← Matrix.mul_assoc A,metricKernel_annihilated A K hA,
      ← Matrix.mul_assoc A,heA,Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  · rw [Matrix.mul_sub,← Matrix.mul_assoc B (correctedKernelPair A K B S),
      heB,Matrix.one_mul,sub_self]

/-- In particular any metric-normal H₀ with P(H₀)=0 is changed exactly
by subtracting its Q-reading times the normalized phase column, provided
the first and second seed columns already match P,Q at the reference. -/
theorem corrected_third_keeps_quiet_compensation (A : GramBlock) (K : GramControls)
    (B : RegisterBlock) (S : SeedColumns) (H₀ : Matrix (Fin 13) (Fin 1) ℝ)
    (hHs : A*H₀=0) (hS : A*S=0) (hSmark : B*S=1) :
    correctedThirdControl A K B S H₀=H₀-S*(B*H₀) := by
  unfold correctedThirdControl
  rw [metricKernel_fixes A K H₀ hHs,corrected_pair_preserves_quiet_seeds A K B S hS hSmark]

theorem analytic_corrected_third_control {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {A : X→GramBlock} {K : X→GramControls} {B : X→RegisterBlock} {S : X→SeedColumns}
    {H₀ : X→Matrix (Fin 13) (Fin 1) ℝ}
    (hA : AnalyticRows A x) (hK : AnalyticRows K x) (hB : AnalyticRows B x)
    (hS : AnalyticRows S x) (h₀ : AnalyticRows H₀ x)
    (hd : (A x*K x).det≠0) (hs : (seedReadings (A x) (K x) (B x) (S x)).det≠0) :
    AnalyticRows (fun y => correctedThirdControl (A y) (K y) (B y) (S y) (H₀ y)) x := by
  have hH := (analytic_metricKernel hA hK hd).mul h₀
  have hE := analytic_correctedKernelPair hA hK hB hS hd hs
  exact hH.sub (hE.mul (hB.mul hH))

#print axioms corrected_third_has_zero_readings
#print axioms corrected_third_keeps_quiet_compensation
#print axioms analytic_corrected_third_control
end
end SAQG.Sections.Gravity.MaterialGramProjection

