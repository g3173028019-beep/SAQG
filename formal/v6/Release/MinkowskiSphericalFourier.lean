import Release.MinkowskiAngularLaw
import Mathlib.Analysis.Fourier.Inversion

/-! Genuine Fourier inversion of the causal 3D spherical average.
The inverse transform and angular average are exchanged using
ordinary integrable product/Fubini estimates, not distributions. -/
namespace SAQG.Release.MinkowskiSphere
open MeasureTheory Metric Set
open scoped FourierTransform Real InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

def planeChar (p x : Space3) : ℂ :=
  Complex.exp ((2*Real.pi*inner ℝ p x : ℝ)*Complex.I)

theorem norm_planeChar (p x : Space3) : ‖planeChar p x‖=1 := by
  rw [planeChar,Complex.norm_exp]
  simp [Complex.mul_re]

theorem planeChar_shift (p x y : Space3) (t : ℝ) :
    planeChar p (x-t • y) =
      planeChar p x * Complex.exp (((-2*Real.pi*t)*inner ℝ p y : ℝ)*Complex.I) := by
  rw [planeChar,planeChar,← Complex.exp_add]
  congr 1
  rw [inner_sub_right,real_inner_smul_right]
  push_cast
  ring

theorem average_planeChar (p x : Space3) (t : ℝ) :
    (∫ ω : Surface3, planeChar p (x-t • (ω:Space3)) ∂unitSphereLaw) =
      planeChar p x * (Real.sinc (2*Real.pi*‖p‖*t):ℂ) := by
  simp_rw [planeChar_shift]
  rw [integral_const_mul,spherical_sinc]
  have e : -2*Real.pi*t*‖p‖=-(2*Real.pi*‖p‖*t) := by ring
  rw [e,Real.sinc_neg]

theorem average_fourierInv (F : Space3→ℂ) (hF : Integrable F) (x : Space3) (t : ℝ) :
    (∫ ω : Surface3, 𝓕⁻ F (x-t • (ω:Space3)) ∂unitSphereLaw) =
      𝓕⁻ (fun p => (Real.sinc (2*Real.pi*‖p‖*t):ℂ)*F p) x := by
  let f : Space3×Surface3 → ℂ := fun z=>planeChar z.1 (x-t • (z.2:Space3))*F z.1
  have hC : Continuous (fun z : Space3×Surface3 => planeChar z.1 (x-t • (z.2:Space3))) := by
    unfold planeChar
    fun_prop
  have hf : Integrable f (volume.prod unitSphereLaw) := by
    apply (hF.comp_fst unitSphereLaw).norm.mono'
    · exact hC.aestronglyMeasurable.mul (hF.comp_fst unitSphereLaw).aestronglyMeasurable
    · exact ae_of_all _ fun z=>by simp [f,norm_planeChar]
  calc
    _ = ∫ ω : Surface3, ∫ p : Space3, f (p,ω) ∂volume ∂unitSphereLaw := by
      simp [Real.fourierInv_eq',f,planeChar,smul_eq_mul]
    _ = ∫ p : Space3, ∫ ω : Surface3, f (p,ω) ∂unitSphereLaw ∂volume :=
      (integral_integral_swap (f:=fun (p:Space3) (ω:Surface3)=>f (p,ω)) hf).symm
    _ = _ := by
      rw [Real.fourierInv_eq']
      congr 1
      funext p
      dsimp only [f]
      rw [integral_mul_const,average_planeChar]
      simp [planeChar,smul_eq_mul,mul_assoc]

#print axioms average_planeChar
#print axioms average_fourierInv
end
end SAQG.Release.MinkowskiSphere
