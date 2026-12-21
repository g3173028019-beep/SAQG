import Dynamics.OrderedBareBudget

/-! The first high-frequency moment of the actual dressed and bare ports.
We remove the common leading inverse frequency using t=1/λ, then
differentiate the exact rational continuation at t=0. -/
noncomputable section
namespace SAQG.Full.Dynamics
open SAQG.Quantum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def portMean (S : SpectralPort ι) : ℝ := ∑ i, S.p i*S.mass i
def portSecond (S : SpectralPort ι) : ℝ := ∑ i, S.p i*S.mass i^2
def scaledAlpha (S : SpectralPort ι) (t : ℝ) : ℝ :=
  ∑ i, S.p i*S.mass i/(1+t*S.mass i^2)
def scaledBeta (S : SpectralPort ι) (t : ℝ) : ℝ :=
  ∑ i, S.p i/(1+t*S.mass i^2)
def scaledPortT (S : SpectralPort ι) (t : ℝ) : ℝ :=
  (scaledBeta S t)^2+t*(scaledAlpha S t)^2
def scaledDressedPort (S : SpectralPort ι) (c t : ℝ) : ℝ :=
  scaledPortT S t/(1+c*t*scaledPortT S t)
def scaledBarePort (S : SpectralPort ι) (c t : ℝ) : ℝ :=
  scaledBeta S t/(1+c*t*scaledPortT S t)

omit [DecidableEq ι] in
private theorem scaledAlpha_zero (S : SpectralPort ι) : scaledAlpha S 0=portMean S := by
  simp [scaledAlpha,portMean]
omit [DecidableEq ι] in
private theorem scaledBeta_zero (S : SpectralPort ι) : scaledBeta S 0=1 := by
  simpa [scaledBeta] using S.p_unit
omit [DecidableEq ι] in
private theorem scaledPortT_zero (S : SpectralPort ι) : scaledPortT S 0=1 := by
  simp [scaledPortT,scaledBeta_zero]

omit [DecidableEq ι] in
private theorem shiftedAtom_deriv (a d : ℝ) :
    HasDerivAt (fun t : ℝ => a/(1+t*d)) (-(a*d)) 0 := by
  have H := (hasDerivAt_const (0:ℝ) a).div
    (((hasDerivAt_id (0:ℝ)).mul_const d).const_add 1) (by norm_num)
  change HasDerivAt ((fun _ : ℝ => a) / fun t => 1+id t*d) (-(a*d)) 0
  simpa only [id_eq,mul_one,one_mul,mul_zero,zero_mul,add_zero,zero_sub,one_pow,div_one] using H

omit [DecidableEq ι] in
private theorem scaledBeta_deriv (S : SpectralPort ι) :
    HasDerivAt (scaledBeta S) (-portSecond S) 0 := by
  rw [portSecond,← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact shiftedAtom_deriv _ _

omit [DecidableEq ι] in
private theorem scaledAlpha_deriv (S : SpectralPort ι) :
    HasDerivAt (scaledAlpha S) (-(∑ i, S.p i*S.mass i*S.mass i^2)) 0 := by
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact shiftedAtom_deriv _ _

omit [DecidableEq ι] in
private theorem scaledPortT_deriv (S : SpectralPort ι) :
    HasDerivAt (scaledPortT S) ((portMean S)^2-2*portSecond S) 0 := by
  have H := ((scaledBeta_deriv S).pow 2).add
    ((hasDerivAt_id (0:ℝ)).mul ((scaledAlpha_deriv S).pow 2))
  convert H using 1
  · rfl
  · simp only [show (scaledAlpha S ^ 2) 0=(scaledAlpha S 0)^2 by rfl,
      scaledAlpha_zero,scaledBeta_zero,id_eq]
    ring

omit [DecidableEq ι] in
private theorem denom_deriv (S : SpectralPort ι) (c : ℝ) :
    HasDerivAt (fun t : ℝ => 1+c*t*scaledPortT S t) c 0 := by
  have H := (((hasDerivAt_id (0:ℝ)).const_mul c).mul (scaledPortT_deriv S)).const_add 1
  simpa [scaledPortT_zero,id_eq] using H

omit [DecidableEq ι] in
theorem actual_dressed_first_squared_frequency (S : SpectralPort ι) (c : ℝ) :
    HasDerivAt (scaledDressedPort S c)
      (-(portSecond S+(portSecond S-(portMean S)^2)+c)) 0 := by
  have H := (scaledPortT_deriv S).div (denom_deriv S c) (by norm_num)
  convert H using 1
  · rfl
  · simp only [mul_zero,zero_mul,add_zero,one_pow,div_one,mul_one,scaledPortT_zero,one_mul]
    ring

omit [DecidableEq ι] in
theorem actual_bare_first_squared_frequency (S : SpectralPort ι) (c : ℝ) :
    HasDerivAt (scaledBarePort S c) (-(portSecond S+c)) 0 := by
  have H := (scaledBeta_deriv S).div (denom_deriv S c) (by norm_num)
  convert H using 1
  · rfl
  · simp only [mul_zero,zero_mul,add_zero,one_pow,div_one,mul_one,scaledBeta_zero,one_mul]
    ring

theorem scaled_actual_ports (S : SpectralPort ι) (c t : ℝ) (ht : 0<t) :
    scaledDressedPort S c t = (compressedPort S.dynamics c t⁻¹)/t ∧
    scaledBarePort S c t = (barePortKernel S c t⁻¹)/t := by
  have ha : S.alpha t⁻¹=t*scaledAlpha S t := by
    unfold SpectralPort.alpha scaledAlpha
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h₀ : 1+t*S.mass i^2 ≠ 0 := by positivity
    have h₁ : t⁻¹+S.mass i^2 ≠ 0 := by positivity
    field_simp [h₀,h₁,ht.ne']
  have hb : S.beta t⁻¹=t*scaledBeta S t := by
    unfold SpectralPort.beta scaledBeta
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h₀ : 1+t*S.mass i^2 ≠ 0 := by positivity
    have h₁ : t⁻¹+S.mass i^2 ≠ 0 := by positivity
    field_simp [h₀,h₁,ht.ne']
  have ht' : S.T t⁻¹=t*scaledPortT S t := by
    unfold SpectralPort.T scaledPortT
    rw [ha,hb]
    field_simp [ht.ne']
    <;> ring
  unfold scaledDressedPort scaledBarePort compressedPort barePortKernel
  rw [S.dynamics_T,ht',hb]
  have hden : 1+c*t*scaledPortT S t=1+c*(t*scaledPortT S t) := by ring
  rw [hden]
  have e (a b : ℝ) : a/b=t*a/b/t := by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
  exact ⟨e _ _,e _ _⟩

#print axioms actual_dressed_first_squared_frequency
#print axioms actual_bare_first_squared_frequency
#print axioms scaled_actual_ports
end SAQG.Full.Dynamics
