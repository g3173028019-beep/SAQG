import Dynamics.OrderSubordination
import Dynamics.PairSpectrum

/-! Exact Gaussian momentum and radial proper-time transforms in the
subordination argument. These are the manuscript's harmonic proper
time and common reciprocal total-time factor, with the π normalizing
the two-dimensional visible momentum measure derived explicitly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace SAQG.Full.Dynamics

def pairLegGaussian (a b p : ℝ) (k : ℝ×ℝ) : ℝ :=
  Real.exp (-a*magSq k-b*magSq (k.1+p,k.2))

theorem pairLegGaussian_integral (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ k, pairLegGaussian a b p k) = Real.pi*resolvedPairDamping (p^2) (a,b) := by
  let h := b*p/(a+b)
  let G := fun k : ℝ×ℝ => Real.exp (-(a+b)*magSq k)
  let C := Real.exp (-p^2*harmonicProperTime a b)
  have hAB : 0 < a+b := add_pos ha hb
  have he (k : ℝ×ℝ) :
      pairLegGaussian a b p k=C*G (k+(h,0)) := by
    unfold pairLegGaussian C G
    rw [← Real.exp_add]
    congr 1
    unfold harmonicProperTime magSq h
    rcases k with ⟨x,y⟩
    change -a*(x^2+y^2)-b*((x+p)^2+y^2)=
      -p^2*(a*b/(a+b))+ (-(a+b)*((x+b*p/(a+b))^2+(y+0)^2))
    field_simp [hAB.ne']
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_add_right_eq_self G (h,0)]
  unfold G
  rw [radial_square_integral (fun x : ℝ => Real.exp (-(a+b)*x)),integral_exp_mul_Ioi (a:= -(a+b)) (neg_lt_zero.2 hAB) 0]
  unfold resolvedPairDamping C
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]
  ring

theorem pairLegGaussian_positive (a b p : ℝ) (k : ℝ×ℝ) : 0 < pairLegGaussian a b p k :=
  Real.exp_pos _

theorem pairLegGaussian_lintegral (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ k, ENNReal.ofReal (pairLegGaussian a b p k)) =
      ENNReal.ofReal (Real.pi*resolvedPairDamping (p^2) (a,b)) := by
  have h := pairLegGaussian_integral a b p ha hb
  have hi : Integrable (pairLegGaussian a b p) := by
    by_contra hn
    rw [integral_undef hn] at h
    have hpos : 0 < Real.pi*resolvedPairDamping (p^2) (a,b) :=
      mul_pos Real.pi_pos (div_pos (Real.exp_pos _) (add_pos ha hb))
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun k => (pairLegGaussian_positive a b p k).le)),h]

theorem complianceTime_radial_lintegral (a b A B z : ℝ)
    (hA : 0 < A) (hB : 0 < B) :
    (∫⁻ l, ENNReal.ofReal (Real.exp (-z*harmonicProperTime a b-(A+B)*l)) ∂ringTime) =
      ENNReal.ofReal (compliancePairDamping a b z (A,B)) := by
  have hh : -(A+B) < 0 := neg_lt_zero.2 (add_pos hA hB)
  have h (l : ℝ) : Real.exp (-z*harmonicProperTime a b-(A+B)*l) =
      Real.exp (-z*harmonicProperTime a b)*Real.exp (-(A+B)*l) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  have hI : Integrable (fun l : ℝ => Real.exp (-(A+B)*l)) ringTime :=
    integrableOn_exp_mul_Ioi hh 0
  have hC : Integrable (fun l : ℝ => Real.exp (-z*harmonicProperTime a b)*Real.exp (-(A+B)*l)) ringTime :=
    hI.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hC (Eventually.of_forall (fun _ => by positivity))]
  unfold ringTime compliancePairDamping
  rw [integral_const_mul,integral_exp_mul_Ioi hh 0]
  simp only [mul_zero,Real.exp_zero,div_eq_mul_inv]
  rw [inv_neg]
  congr 1
  ring

theorem chart_harmonic_time (T u : ℝ) (ht : 0 < T) :
    harmonicProperTime (T*(1-u)) (T*u) = T*parameterFraction u := by
  unfold harmonicProperTime parameterFraction
  rw [show T*(1-u)+T*u=T by ring]
  field_simp [ht.ne']

#print axioms pairLegGaussian_lintegral
#print axioms complianceTime_radial_lintegral
#print axioms chart_harmonic_time
end SAQG.Full.Dynamics
