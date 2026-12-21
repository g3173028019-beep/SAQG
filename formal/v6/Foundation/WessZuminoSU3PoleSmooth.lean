import Foundation.WessZuminoSU3PoleDeformation
import Foundation.WessZuminoSU3HemisphereSections

/-! Ambient smoothness of the genuine avoided-pole chart and its
matrix deformation, on explicitly specified open nonzero-denominator
domains. This is valid at arbitrary omitted poles after left translation. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def su3StereoOpen : Set SU3Column := {v | su3Latitude v ≠ 1}

noncomputable def su3LatitudeCLM : SU3Column →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj 2)

noncomputable def su3Horizontal5CLM : SU3Column →L[ℝ] Real5 :=
  ContinuousLinearMap.pi ![
    Complex.reCLM.comp (ContinuousLinearMap.proj 0),
    Complex.imCLM.comp (ContinuousLinearMap.proj 0),
    Complex.reCLM.comp (ContinuousLinearMap.proj 1),
    Complex.imCLM.comp (ContinuousLinearMap.proj 1),
    Complex.imCLM.comp (ContinuousLinearMap.proj 2)]

theorem su3StereoOpen_isOpen : IsOpen su3StereoOpen :=
  isOpen_ne_fun su3LatitudeCLM.continuous continuous_const

theorem su3StereoOpen_in_pole (v : SU3Column) (h : v ∈ su3StereoOpen) :
    v ∈ su3PoleOpen := by
  intro h2
  exact h (by simp [su3Latitude,h2])

theorem su3Assemble5_contDiff (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun pr : Real5 × ℝ => su3Assemble5 pr.1 pr.2) := by
  have h (i : Fin 5) : ContDiff ℝ n (fun pr : Real5 × ℝ => pr.1 i) :=
    (ContinuousLinearMap.proj i : Real5 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hMk {a b : Real5 × ℝ → ℝ} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
      ContDiff ℝ n (fun pr => Complex.mk (a pr) (b pr)) := by
    have hf : (fun pr => Complex.mk (a pr) (b pr)) =
        fun pr => (a pr : ℂ) + (b pr : ℂ)*Complex.I := by
      funext pr
      apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    rw [hf]
    exact (Complex.ofRealCLM.contDiff.comp ha).add
      ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const)
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact hMk (h 0) (h 1)
  · exact hMk (h 2) (h 3)
  · exact hMk contDiff_snd (h 4)

theorem su3Pythagorean5_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n su3Pythagorean5 := by
  have h (i : Fin 5) : ContDiff ℝ n (fun p : Real5 => (p i)^2) :=
    (ContinuousLinearMap.proj i : Real5 →L[ℝ] ℝ).contDiff.pow 2
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)

theorem su3Stereo_contDiffOn (n : WithTop ℕ∞) : ContDiffOn ℝ n su3Stereo su3StereoOpen := by
  have hr : ContDiff ℝ n su3Latitude := su3LatitudeCLM.contDiff
  have hh : ContDiff ℝ n su3Horizontal5 := by
    have hv (i : Fin 3) : ContDiff ℝ n (fun v : SU3Column => v i) :=
      (ContinuousLinearMap.proj i : SU3Column →L[ℝ] ℂ).contDiff
    apply contDiff_pi.2
    intro i
    fin_cases i
    · exact Complex.reCLM.contDiff.comp (hv 0)
    · exact Complex.imCLM.contDiff.comp (hv 0)
    · exact Complex.reCLM.contDiff.comp (hv 1)
    · exact Complex.imCLM.contDiff.comp (hv 1)
    · exact Complex.imCLM.contDiff.comp (hv 2)
  have hD : ContDiff ℝ n (fun v => 1-su3Latitude v) := contDiff_const.sub hr
  exact (hD.contDiffOn.inv (fun _ h => sub_ne_zero.mpr (Ne.symm h))).smul hh.contDiffOn

theorem su3StereoInv_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n su3StereoInv := by
  let s := su3Pythagorean5
  have hs := su3Pythagorean5_contDiff n
  have hD : ContDiff ℝ n (fun p => 1+s p) := contDiff_const.add hs
  have hd (p : Real5) : 1+s p ≠ 0 := by
    have h : 0 < 1+s p := by linarith [su3Pythagorean5_nonneg p]
    exact h.ne'
  have hU : ContDiff ℝ n (fun p : Real5 => (2/(1+s p)) • p) :=
    (contDiff_const.div hD hd).smul contDiff_id
  have hr : ContDiff ℝ n (fun p : Real5 => (s p-1)/(1+s p)) :=
    (hs.sub contDiff_const).div hD hd
  exact (su3Assemble5_contDiff n).comp (hU.prodMk hr)

theorem su3StereoContract_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun tv : ℝ × SU3Column => su3StereoContract tv.1 tv.2)
      (Prod.snd ⁻¹' su3StereoOpen) := by
  have hX : ContDiffOn ℝ n (fun tv : ℝ × SU3Column => su3Stereo tv.2)
      (Prod.snd ⁻¹' su3StereoOpen) :=
    (su3Stereo_contDiffOn n).comp contDiff_snd.contDiffOn (fun _ h => h)
  exact (su3StereoInv_contDiff n).comp_contDiffOn
    ((contDiffOn_const.sub contDiff_fst.contDiffOn).smul hX)

theorem su3PoleFiberCoordinate_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3PoleFiberCoordinate (su3LastColumn ⁻¹' su3StereoOpen) := by
  have hv : ContDiff ℝ n su3LastColumn := su3LastColumnCLM.contDiff
  have hS : ContDiffOn ℝ n (fun U => su3PoleSection (su3LastColumn U))
      (su3LastColumn ⁻¹' su3StereoOpen) :=
    (su3PoleSection_contDiffOn n).comp hv.contDiffOn (fun _ h => su3StereoOpen_in_pole _ h)
  exact (daggerCLM.contDiff.comp_contDiffOn hS).mul contDiffOn_id

end SAQG.Foundation.WessZumino
