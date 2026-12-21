import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Section 22's stated leading quadratic oscillator on its common CCR
core. This is an exact ordered algebraic computation for that oscillator,
not a proof of the spin-to-oscillator approximation or of its domain. -/
noncomputable section
namespace SAQG.Full.Dynamics.DoubleArm

def oscillatorGap (α B₀ : ℝ) : ℝ := Real.sqrt (α*(α+2*B₀))
def oscillatorExcess (α B₀ : ℝ) : ℝ := (oscillatorGap α B₀-α)/2
def oscillatorSqueeze (α B₀ : ℝ) : ℝ := Real.sqrt (oscillatorGap α B₀/α)

theorem oscillator_gap_and_excess (α B₀ : ℝ) (hα : 0<α) (hB : 0<B₀) :
    (oscillatorGap α B₀)^2=α*(α+2*B₀) ∧ α<oscillatorGap α B₀ ∧
      0<oscillatorExcess α B₀ := by
  have hQ : 0≤α*(α+2*B₀) := by positivity
  have hS : (oscillatorGap α B₀)^2=α*(α+2*B₀) := Real.sq_sqrt hQ
  have hD : α^2<(oscillatorGap α B₀)^2 := by rw [hS]; nlinarith
  have hG : α<oscillatorGap α B₀ := by
    by_contra! H
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg (α*(α+2*B₀))) H 2
    exact (not_le_of_gt hD) he
  exact ⟨hS,hG,half_pos (sub_pos.2 hG)⟩

theorem oscillator_squeeze_identity (α B₀ : ℝ) (hα : 0<α) (hB : 0≤B₀) :
    let ω := oscillatorGap α B₀
    let s := oscillatorSqueeze α B₀
    0<ω ∧ 0<s ∧ ω*s^2=α+2*B₀ ∧ ω*(s⁻¹)^2=α := by
  intro ω s
  have hQ : 0<α*(α+2*B₀) := by positivity
  have hω : 0<ω := Real.sqrt_pos.2 hQ
  have hω₂ : ω^2=α*(α+2*B₀) := Real.sq_sqrt hQ.le
  have hS : 0<s := Real.sqrt_pos.2 (div_pos hω hα)
  have hS₂ : s^2=ω/α := Real.sq_sqrt (div_pos hω hα).le
  refine ⟨hω,hS,?_,?_⟩
  · rw [hS₂,show ω*(ω/α)=ω^2/α by ring,hω₂]
    field_simp
  · rw [inv_pow,hS₂]
    field_simp [hα.ne',hω.ne']

variable {A : Type*} [Ring A] [Algebra ℂ A]

def lowerMode (Q P : A) : A := Q+Complex.I • P
def raiseMode (Q P : A) : A := Q-Complex.I • P

private theorem complex_i_square : Complex.I*Complex.I=-(1:ℂ) := Complex.I_mul_I

theorem oscillator_number_form (Q P : A)
    (hCCR : Q*P-P*Q=Complex.I • (1:A)) :
    raiseMode Q P*lowerMode Q P=Q^2+P^2-1 ∧
      lowerMode Q P*raiseMode Q P=Q^2+P^2+1 := by
  have hI : Complex.I • (Q*P-P*Q)=-(1:A) := by
    rw [hCCR,smul_smul,complex_i_square,neg_one_smul]
  have hExpand₁ :
      raiseMode Q P*lowerMode Q P=Q^2+P^2+Complex.I • (Q*P-P*Q) := by
    unfold raiseMode lowerMode
    simp only [sub_mul,mul_add,mul_smul_comm,smul_mul_assoc,smul_smul,complex_i_square,
      neg_one_smul,smul_sub,pow_two]
    abel
  have hExpand₂ :
      lowerMode Q P*raiseMode Q P=Q^2+P^2-Complex.I • (Q*P-P*Q) := by
    unfold raiseMode lowerMode
    simp only [add_mul,mul_add,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub,
      smul_smul,complex_i_square,neg_one_smul,pow_two]
    abel
  rw [hI] at hExpand₁ hExpand₂
  exact ⟨by simpa only [sub_eq_add_neg] using hExpand₁,by simpa only [sub_neg_eq_add] using hExpand₂⟩

def quadraticLoad (α B₀ : ℝ) (q p : A) : A :=
  ((α/2:ℝ):ℂ) • p^2+(((α+2*B₀)/2:ℝ):ℂ) • q^2-((α/2:ℝ):ℂ) • (1:A)

def strainedQ (α B₀ : ℝ) (q : A) : A := (oscillatorSqueeze α B₀:ℂ) • q
def strainedP (α B₀ : ℝ) (p : A) : A := (((oscillatorSqueeze α B₀)⁻¹:ℝ):ℂ) • p

theorem squeezed_canonical_pair (α B₀ : ℝ) (hα : 0<α) (hB : 0≤B₀)
    (q p : A) (hCCR : q*p-p*q=Complex.I • (1:A)) :
    strainedQ α B₀ q*strainedP α B₀ p-strainedP α B₀ p*strainedQ α B₀ q =
      Complex.I • (1:A) := by
  have hs := (oscillator_squeeze_identity α B₀ hα hB).2.1
  let s := oscillatorSqueeze α B₀
  have hsc : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
  have he : (s:ℂ)*((s⁻¹:ℝ):ℂ)=1 := by
    rw [Complex.ofReal_inv, mul_inv_cancel₀ hsc]
  have he' : ((s⁻¹:ℝ):ℂ)*(s:ℂ)=1 := by rw [mul_comm,he]
  change ((s:ℂ) • q)*(((s⁻¹:ℝ):ℂ) • p)-(((s⁻¹:ℝ):ℂ) • p)*((s:ℂ) • q)=_
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,he,he',one_smul]
  exact hCCR

theorem quadratic_load_number_form (α B₀ : ℝ) (hα : 0<α) (hB : 0≤B₀)
    (q p : A) (hCCR : q*p-p*q=Complex.I • (1:A)) :
    let Q := strainedQ α B₀ q
    let P := strainedP α B₀ p
    let ω := oscillatorGap α B₀
    quadraticLoad α B₀ q p =
      ((ω/2:ℝ):ℂ) • (raiseMode Q P*lowerMode Q P)+(oscillatorExcess α B₀:ℂ) • (1:A) := by
  intro Q P ω
  have hS := oscillator_squeeze_identity α B₀ hα hB
  obtain ⟨hω,hs,hq,hp⟩ := hS
  have hqp := (oscillator_number_form Q P (squeezed_canonical_pair α B₀ hα hB q p hCCR)).1
  rw [hqp]
  let s := oscillatorSqueeze α B₀
  have heQ : Q^2=(s:ℂ)^2 • q^2 := by
    change ((s:ℂ) • q)^2=(s:ℂ)^2 • q^2
    simp only [pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]
  have heP : P^2=((s⁻¹:ℝ):ℂ)^2 • p^2 := by
    change (((s⁻¹:ℝ):ℂ) • p)^2=((s⁻¹:ℝ):ℂ)^2 • p^2
    simp only [pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]
  have hcQ : ((ω/2:ℝ):ℂ)*(s:ℂ)^2 = (((α+2*B₀)/2:ℝ):ℂ) := by
    have H : ω/2*s^2=(α+2*B₀)/2 := by
      calc
        _ = (ω*s^2)/2 := by ring
        _ = _ := by rw [hq]
    exact_mod_cast H
  have hcP : ((ω/2:ℝ):ℂ)*((s⁻¹:ℝ):ℂ)^2 = ((α/2:ℝ):ℂ) := by
    have H : ω/2*(s⁻¹)^2=α/2 := by
      calc
        _ = (ω*(s⁻¹)^2)/2 := by ring
        _ = _ := by rw [hp]
    exact_mod_cast H
  unfold quadraticLoad oscillatorExcess
  rw [heQ,heP,smul_sub,smul_add,smul_smul,smul_smul,hcQ,hcP]
  change _ = _ - ((ω/2:ℝ):ℂ) • (1:A)+(((ω-α)/2:ℝ):ℂ) • (1:A)
  have hc : -((ω/2:ℝ):ℂ)+(((ω-α)/2:ℝ):ℂ) = -((α/2:ℝ):ℂ) := by
    have H : -(ω/2)+(ω-α)/2=-(α/2) := by ring
    exact_mod_cast H
  have hConst : (-((ω/2:ℝ):ℂ)) • (1:A)+(((ω-α)/2:ℝ):ℂ) • (1:A) =
      -((α/2:ℝ):ℂ) • (1:A) := by
    rw [← add_smul,hc]
  have hRight :
      (((α+2*B₀)/2:ℝ):ℂ) • q^2+((α/2:ℝ):ℂ) • p^2-((ω/2:ℝ):ℂ) • (1:A)+
        (((ω-α)/2:ℝ):ℂ) • (1:A) =
      (((α+2*B₀)/2:ℝ):ℂ) • q^2+((α/2:ℝ):ℂ) • p^2-((α/2:ℝ):ℂ) • (1:A) := by
    calc
      _ = (((α+2*B₀)/2:ℝ):ℂ) • q^2+((α/2:ℝ):ℂ) • p^2+
          ((-((ω/2:ℝ):ℂ)) • (1:A)+(((ω-α)/2:ℝ):ℂ) • (1:A)) := by
        simp only [neg_smul]
        abel
      _ = _ := by rw [hConst,neg_smul,sub_eq_add_neg]
  rw [hRight]
  abel

theorem squeezed_oscillator_raising_spacing (α B₀ : ℝ) (hα : 0<α) (hB : 0≤B₀)
    (q p : A) (hCCR : q*p-p*q=Complex.I • (1:A)) :
    let Q := strainedQ α B₀ q
    let P := strainedP α B₀ p
    let T := quadraticLoad α B₀ q p
    T*raiseMode Q P-raiseMode Q P*T=(oscillatorGap α B₀:ℂ) • raiseMode Q P := by
  intro Q P T
  let b := lowerMode Q P
  let a := raiseMode Q P
  let ω := oscillatorGap α B₀
  have H := oscillator_number_form Q P (squeezed_canonical_pair α B₀ hα hB q p hCCR)
  have hBa : b*a-a*b=(2:ℂ) • (1:A) := by
    change lowerMode Q P*raiseMode Q P-raiseMode Q P*lowerMode Q P=_
    rw [H.1,H.2]
    module
  have hT : T=((ω/2:ℝ):ℂ) • (a*b)+(oscillatorExcess α B₀:ℂ) • (1:A) :=
    quadratic_load_number_form α B₀ hα hB q p hCCR
  change T*a-a*T=(ω:ℂ) • a
  rw [hT]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have e : ((ω/2:ℝ):ℂ) • (a*b*a)+(oscillatorExcess α B₀:ℂ) • a-
      (((ω/2:ℝ):ℂ) • (a*(a*b))+(oscillatorExcess α B₀:ℂ) • a) =
      ((ω/2:ℝ):ℂ) • (a*(b*a-a*b)) := by
    rw [mul_sub,← mul_assoc a b a,smul_sub]
    abel
  rw [e,hBa,mul_smul_comm,mul_one,smul_smul]
  congr 1
  push_cast
  ring

#print axioms oscillator_gap_and_excess
#print axioms quadratic_load_number_form
#print axioms squeezed_oscillator_raising_spacing
end SAQG.Full.Dynamics.DoubleArm
