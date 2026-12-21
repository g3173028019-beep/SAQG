import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Tactic

/-! Flat rectangular cover Fourier engine for §27, manuscript 45f0de4,
equation specimen:closedpulse. This step treats the Haar-normalized
two-torus and literal one-dimensional periodic boundary cancellation. -/
namespace SAQG.Gravity.Section27Fourier
open MeasureTheory Complex
open scoped Topology
noncomputable section

abbrev Torus := UnitAddTorus (Fin 2)
abbrev Plane := Fin 2 → ℝ
abbrev Wave := Fin 2 → ℤ

def wrap (x : Plane) : Torus := fun i => (x i : UnitAddCircle)
def oneHaar : Measure UnitAddCircle := AddCircle.haarAddCircle

local instance : IsFiniteMeasure oneHaar :=
  inferInstanceAs (IsFiniteMeasure (AddCircle.haarAddCircle (T := 1)))

/-- The complex factor from the derivative of the positive frequency
monomial on the normalized torus. -/
def waveRate (n : ℤ) : ℂ := (2 : ℂ) * Real.pi * Complex.I * n

private theorem waveRate_ne {n : ℤ} (hn : n ≠ 0) : waveRate n ≠ 0 := by
  unfold waveRate
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero) (by exact_mod_cast hn)

theorem circle_coeff_on_unit (f : UnitAddCircle → ℂ) (n : ℤ) :
    AddCircle.fourierCoeff f n =
      AddCircle.fourierCoeffOn (by norm_num : (0:ℝ)<1)
        (fun x : ℝ => f (x : UnitAddCircle)) n := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral f n 0, AddCircle.fourierCoeffOn_eq_integral]
  norm_num

/-- Exact periodic endpoint derivative coefficient for sufficiently
regular circle pullbacks. The zero mode uses endpoint FTC. -/
theorem circle_coeff_derivative
    (f g : UnitAddCircle → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f (t : UnitAddCircle))
      (g (x : UnitAddCircle)) x) (n : ℤ) :
    AddCircle.fourierCoeff g n = waveRate n * AddCircle.fourierCoeff f n := by
  have H : Continuous fun t : ℝ => f (t : UnitAddCircle) :=
    hf.comp (AddCircle.continuous_mk' (1:ℝ))
  have G : Continuous fun t : ℝ => g (t : UnitAddCircle) :=
    hg.comp (AddCircle.continuous_mk' (1:ℝ))
  have E : ((1:ℝ) : UnitAddCircle) = ((0:ℝ) : UnitAddCircle) := by
    simp
  by_cases hn : n=0
  · subst n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral g 0 0]
    simp only [one_div_one, zero_add, neg_zero, AddCircle.fourier_zero,
      one_smul, waveRate, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (G.intervalIntegrable 0 1),E,
      sub_self]
  · rw [circle_coeff_on_unit f n,circle_coeff_on_unit g n]
    have B := AddCircle.fourierCoeffOn_of_hasDerivAt_Ioo
      (by norm_num : (0:ℝ)<1) hn H.continuousOn (fun x _=>hd x) (G.intervalIntegrable 0 1)
    rw [E,sub_self,mul_zero,zero_sub] at B
    norm_num only [Complex.ofReal_one,Complex.ofReal_zero,sub_zero,one_mul] at B
    have R : (-2:ℂ) * Real.pi * Complex.I * n = -waveRate n := by unfold waveRate; ring
    rw [R] at B
    have P := waveRate_ne hn
    field_simp [P] at B
    linear_combination -B

private def torusPair (p : UnitAddCircle × UnitAddCircle) : Torus := ![p.1,p.2]

private theorem continuous_torusPair : Continuous torusPair := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private theorem torusCoeff_prod (f : Torus → ℂ) (n : Wave) :
    UnitAddTorus.mFourierCoeff f n =
      ∫ p : UnitAddCircle × UnitAddCircle,
        (AddCircle.fourier (-(n 0)) p.1 * AddCircle.fourier (-(n 1)) p.2) * f (torusPair p)
          ∂oneHaar.prod oneHaar := by
  let E := MeasurableEquiv.finTwoArrow (α := UnitAddCircle)
  have EP : MeasurePreserving E (Measure.pi fun _ : Fin 2=>oneHaar) (oneHaar.prod oneHaar) :=
    measurePreserving_finTwoArrow oneHaar
  let g := fun p : UnitAddCircle × UnitAddCircle =>
    (AddCircle.fourier (-(n 0)) p.1 * AddCircle.fourier (-(n 1)) p.2) * f (torusPair p)
  rw [← EP.integral_comp' g]
  unfold UnitAddTorus.mFourierCoeff
  change (∫ x, UnitAddTorus.mFourier (-n) x • f x ∂(Measure.pi fun _ : Fin 2=>oneHaar)) = _
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have eta : torusPair (E t)=t := by
    funext j
    fin_cases j <;> rfl
  change UnitAddTorus.mFourier (-n) t • f t =
    (AddCircle.fourier (-(n 0)) (E t).1 * AddCircle.fourier (-(n 1)) (E t).2) * f (torusPair (E t))
  rw [eta]
  simp [UnitAddTorus.mFourier,Fin.prod_univ_two,E,MeasurableEquiv.finTwoArrow,smul_eq_mul]

private theorem torusCoeff_integrand (f : Torus → ℂ) (hf : Continuous f) (n : Wave) :
    Integrable (fun p : UnitAddCircle × UnitAddCircle=>
      (AddCircle.fourier (-(n 0)) p.1 * AddCircle.fourier (-(n 1)) p.2) * f (torusPair p))
      (oneHaar.prod oneHaar) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (((map_continuous (AddCircle.fourier (-(n 0)))).comp continuous_fst).mul
    ((map_continuous (AddCircle.fourier (-(n 1)))).comp continuous_snd)).mul
    (hf.comp continuous_torusPair)

/-- Actual Haar product Fubini along the first axis, including the
other coordinate's character with unit normalization. -/
theorem torusCoeff_fubini_zero (f : Torus → ℂ) (hf : Continuous f) (n : Wave) :
    UnitAddTorus.mFourierCoeff f n =
      ∫ y, AddCircle.fourier (-(n 1)) y *
        AddCircle.fourierCoeff (fun x=>f ![x,y]) (n 0) ∂oneHaar := by
  rw [torusCoeff_prod f n,integral_prod_symm _ (torusCoeff_integrand f hf n)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change (∫ x : UnitAddCircle, (_*_) * f ![x,y] ∂oneHaar) =
    AddCircle.fourier (-(n 1)) y * (∫ x : UnitAddCircle, AddCircle.fourier (-(n 0)) x • f ![x,y] ∂oneHaar)
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (_*_) * f ![x,y] = _ * (_ • f ![x,y])
  rw [smul_eq_mul]
  ring

/-- Actual Haar product Fubini along the second axis. -/
theorem torusCoeff_fubini_one (f : Torus → ℂ) (hf : Continuous f) (n : Wave) :
    UnitAddTorus.mFourierCoeff f n =
      ∫ x, AddCircle.fourier (-(n 0)) x *
        AddCircle.fourierCoeff (fun y=>f ![x,y]) (n 1) ∂oneHaar := by
  rw [torusCoeff_prod f n,integral_prod _ (torusCoeff_integrand f hf n)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∫ y : UnitAddCircle, (_*_) * f ![x,y] ∂oneHaar) =
    AddCircle.fourier (-(n 0)) x * (∫ y : UnitAddCircle, AddCircle.fourier (-(n 1)) y • f ![x,y] ∂oneHaar)
  rw [←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change (_*_) * f ![x,y] = _ * (_ • f ![x,y])
  rw [smul_eq_mul]
  ring

#print axioms circle_coeff_on_unit
#print axioms circle_coeff_derivative
#print axioms torusCoeff_fubini_zero
#print axioms torusCoeff_fubini_one

end
end SAQG.Gravity.Section27Fourier
