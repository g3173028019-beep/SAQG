import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Original §4.04: the literal first positive zero of Mathlib's Bessel
J₀, its real radial profile and Sturm identity, not a named numerical constant. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace SAQG.Foundation.EndpointBesselFirstRoot
open Set Filter
open scoped Topology
noncomputable section

def Jzero (x : ℝ) : ℝ := (Complex.besselJ 0 (x:ℂ)).re
def Jone (x : ℝ) : ℝ := (Complex.besselJ 1 (x:ℂ)).re
def besselFlux (x : ℝ) : ℝ := -x*Jone x

theorem Jzero_literal (x : ℝ) : Complex.besselJ 0 (x:ℂ)=(Jzero x:ℂ) := by
  have E : Complex.besselJ 0 (x:ℂ) =
      ((∑' n : ℕ, (1/((n.factorial:ℝ)*(n.factorial:ℝ))) * (-(x/2)^2)^n : ℝ):ℂ) := by
    have hC (n : ℕ) : Complex.regularizedHGFunCoeff 0 {1} n=
        (1:ℂ)/((n.factorial:ℂ)*(n.factorial:ℂ)) := by
      simp [Complex.regularizedHGFunCoeff,add_comm,Complex.Gamma_nat_eq_factorial]
    rw [Complex.besselJ_def]
    dsimp only
    rw [Complex.cpow_zero,one_mul,zero_add,Complex.regularizedHGFun,Complex.regularizedHGFunSeries,
      ← FormalMultilinearSeries.ofScalarsSum,FormalMultilinearSeries.ofScalarsSum_eq_tsum,
      Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [hC,smul_eq_mul]
    push_cast; rfl
  rw [E]
  change _ = ((Complex.besselJ 0 (x:ℂ)).re:ℂ)
  rw [E,Complex.ofReal_re]

private theorem Jzero_complexDiff (x : ℝ) :
    DifferentiableAt ℂ (Complex.besselJ 0) (x:ℂ) := by
  simpa only [Int.cast_zero] using (Complex.analyticAt_besselJ_int 0 (x:ℂ)).differentiableAt

private theorem Jone_complexDiff (x : ℝ) :
    DifferentiableAt ℂ (Complex.besselJ 1) (x:ℂ) := by
  simpa only [Int.cast_one] using (Complex.analyticAt_besselJ_int 1 (x:ℂ)).differentiableAt

private theorem Jzero_diff (x : ℝ) : DifferentiableAt ℝ Jzero x :=
  (Jzero_complexDiff x).hasDerivAt.real_of_complex.differentiableAt

private theorem Jone_diff (x : ℝ) : DifferentiableAt ℝ Jone x :=
  (Jone_complexDiff x).hasDerivAt.real_of_complex.differentiableAt

theorem Jzero_continuous : Continuous Jzero := continuous_iff_continuousAt.2 fun x=>(Jzero_diff x).continuousAt
theorem Jone_continuous : Continuous Jone := continuous_iff_continuousAt.2 fun x=>(Jone_diff x).continuousAt

@[simp] theorem Jzero_zero : Jzero 0=1 := by simp [Jzero,Complex.besselJ_zero]

theorem Jzero_derivative {x : ℝ} (hx : x≠0) : HasDerivAt Jzero (-Jone x) x := by
  have h := (Jzero_complexDiff x).hasDerivAt.real_of_complex
  have e := congrArg Complex.re (Complex.mul_deriv_besselJ_eq_besselJ_add_one_int 0 (x:ℂ))
  simp only [Int.cast_zero,zero_add,zero_mul,zero_sub,Complex.neg_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  have ee : (deriv (Complex.besselJ 0) (x:ℂ)).re = -Jone x := by
    apply mul_left_cancel₀ hx
    unfold Jone
    rw [mul_neg]
    exact e
  rw [ee] at h
  exact h

theorem Jzero_derivative_all (x : ℝ) : HasDerivAt Jzero (-Jone x) x := by
  by_cases H : x=0
  · subst x
    have h := (Jzero_complexDiff 0).hasDerivAt.real_of_complex
    have g := congrArg Complex.re (Complex.two_mul_deriv_besselJ_int 0 0)
    simp only [Int.cast_zero,zero_sub,zero_add] at g
    have p : (deriv (Complex.besselJ 0) (0:ℂ)).re = 0 := by
      simp [Complex.besselJ_zero,Complex.mul_re] at g
      linarith
    simp only [Complex.ofReal_zero] at h
    rw [p] at h
    have z : Jone 0=0 := by simp [Jone,Complex.besselJ_zero]
    rw [z,neg_zero]
    exact h
  · exact Jzero_derivative H

theorem besselFlux_derivative (x : ℝ) :
    HasDerivAt besselFlux (-x*Jzero x) x := by
  have d := Jone_diff x
  have h := ((hasDerivAt_id x).neg).mul d.hasDerivAt
  have hd := (Jone_complexDiff x).hasDerivAt.real_of_complex
  have hder : deriv Jone x=(deriv (Complex.besselJ 1) (x:ℂ)).re := by
    exact hd.deriv
  have e := congrArg Complex.re (Complex.mul_deriv_besselJ_eq_besselJ_sub_one_int 1 (x:ℂ))
  simp only [Int.cast_one,sub_self,one_mul,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  have eh : -(1:ℝ)*Jone x+-x*deriv Jone x=-x*Jzero x := by
    rw [hder]
    unfold Jzero Jone
    linarith
  change HasDerivAt besselFlux (-(1:ℝ)*Jone x+-x*deriv Jone x) x at h
  rwa [eh] at h

theorem Jzero_positive_if_no_earlier_root {b : ℝ} (hb : 0<b)
    (hn : ∀ x : ℝ, 0<x → x≤b → Jzero x≠0) : 0<Jzero b := by
  by_contra! h
  obtain ⟨z,hz,hEq⟩ := (intermediate_value_Icc' hb.le Jzero_continuous.continuousOn)
    (show (0:ℝ)∈Icc (Jzero b) (Jzero 0) from ⟨h,by simp⟩)
  have zp : 0<z := lt_of_le_of_ne hz.1 (by
    intro e
    rw [←e,Jzero_zero] at hEq
    norm_num at hEq)
  exact hn z zp hz.2 hEq

theorem actual_BesselJ0_has_positive_zero : ∃ x : ℝ, 0<x ∧ Jzero x=0 := by
  by_contra! hn
  have H (x : ℝ) (hx : 0<x) : 0<Jzero x :=
    Jzero_positive_if_no_earlier_root hx (fun y hy _=>hn y hy)
  have fAnti : StrictAntiOn besselFlux (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · unfold besselFlux
      exact (continuous_id.neg.mul Jone_continuous).continuousOn
    · intro x hx
      rw [interior_Ici,mem_Ioi] at hx
      rw [(besselFlux_derivative x).deriv]
      nlinarith [H x hx]
  have f0 : besselFlux 0=0 := by simp [besselFlux]
  have f1 : besselFlux 1<0 := by
    rw [←f0]
    exact fAnti (by simp) (by simp) zero_lt_one
  let m := besselFlux 1
  let G := fun x : ℝ=>Jzero x-m*Real.log x
  have GD {x : ℝ} (hx : 0<x) : HasDerivAt G ((besselFlux x-m)/x) x := by
    have q := (Jzero_derivative hx.ne').sub ((Real.hasDerivAt_log hx.ne').const_mul m)
    have e : -Jone x-m*x⁻¹=(besselFlux x-m)/x := by
      unfold besselFlux
      field_simp [hx.ne']
    rw [←e]
    exact q
  have gAnti : AntitoneOn G (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · exact fun x hx=>(GD (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici,mem_Ioi] at hx
      exact (GD (zero_lt_one.trans hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici,mem_Ioi] at hx
      have hp := zero_lt_one.trans hx
      rw [(GD hp).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (fAnti.antitoneOn (by norm_num) hp.le hx.le)) hp.le
  let r := Jzero 1/(-m)+1
  have rm : 0< -m := neg_pos.mpr f1
  have rp : 0<r := by dsimp [r]; positivity [H 1 zero_lt_one]
  have hx : (1:ℝ)≤Real.exp r := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr rp.le
  have hg : G (Real.exp r)≤G 1 := gAnti (by simp) hx hx
  have hu : Jzero (Real.exp r)≤m := by
    dsimp [G] at hg
    rw [Real.log_exp,Real.log_one,mul_zero,sub_zero] at hg
    have e : m*r= -Jzero 1+m := by dsimp [r]; field_simp [show m≠0 from f1.ne]
    linarith
  exact not_lt_of_ge (hu.trans f1.le) (H _ (Real.exp_pos r))

theorem actual_BesselJ0_first_positive_zero :
    ∃ j : ℝ, 0<j ∧ Complex.besselJ 0 (j:ℂ)=0 ∧ ∀ x : ℝ, 0<x → x<j → 0<Jzero x := by
  have hz : ∀ᶠ x in 𝓝 (0:ℝ), Jzero x ∈ Ioi (0:ℝ) :=
    Jzero_continuous.continuousAt (Ioi_mem_nhds (by simp))
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.1 hz
  have hsep {x : ℝ} (hx : 0<x) (h0 : Jzero x=0) : ε≤x := by
    by_contra! l
    have h := H (show dist x 0<ε by rw [Real.dist_eq,sub_zero,abs_of_pos hx]; exact l)
    simp [h0] at h
  let S := Ici ε∩Jzero ⁻¹' ({0}:Set ℝ)
  have NS : S.Nonempty := by
    obtain ⟨x,hp,h0⟩ := actual_BesselJ0_has_positive_zero
    exact ⟨x,hsep hp h0,h0⟩
  have CS : IsClosed S := isClosed_Ici.inter (isClosed_singleton.preimage Jzero_continuous)
  have BS : BddBelow S := ⟨ε,fun _ h=>h.1⟩
  have JS := CS.csInf_mem NS BS
  change ε≤sInf S ∧ Jzero (sInf S)=0 at JS
  refine ⟨sInf S,hε.trans_le JS.1,?_,?_⟩
  · rw [Jzero_literal,JS.2,Complex.ofReal_zero]
  · intro x xp xj
    apply Jzero_positive_if_no_earlier_root xp
    intro y yp yx yz
    have ys : y∈S := ⟨hsep yp yz,yz⟩
    exact not_lt_of_ge (csInf_le BS ys) (yx.trans_lt xj)

#print axioms Jzero_literal
#print axioms Jzero_derivative
#print axioms Jzero_derivative_all
#print axioms besselFlux_derivative
#print axioms actual_BesselJ0_first_positive_zero
end
end SAQG.Foundation.EndpointBesselFirstRoot
