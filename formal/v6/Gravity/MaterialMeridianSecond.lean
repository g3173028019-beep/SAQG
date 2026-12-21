import Gravity.QuietAnalyticMeridian

/-! Actual scalar second jets of the quiet analytic equator. These are
derivatives of the forward field's source functions, not independent
curvature parameters. -/
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 700000

theorem actual_meridian_first_rates_second_derivatives (S0 d : ℝ)
    (hd : d≠0) (h0 : 0<S0^2-d^2) :
    HasDerivAt (B₁ S0 d) (-1/(2*B S0 d 0)) 0 ∧
    HasDerivAt (f₁ S0 d) (-1/(2*d)) 0 ∧
    HasDerivAt (Z₁ S0 d) 0 0 := by
  have hS : S0≠0 := by
    intro h; rw [h] at h0; nlinarith
  have hrad : 0<S S0 0^2-d^2 := by simpa [S] using h0
  have hBn : B S0 d 0≠0 := (Real.sqrt_pos.2 hrad).ne'
  have hBz : B₁ S0 d 0=0 := by simp [B₁,S₁]
  have hfz : f₁ S0 d 0=0 := by simp [f₁,hBz]
  have hS₁ : HasDerivAt (S₁ S0) (-1/(2*S0)) 0 := by
    have H := (((hasDerivAt_id (0:ℝ)).const_mul (2:ℝ)).neg).div_const (4*S0)
    change HasDerivAt (S₁ S0) _ 0 at H
    exact H.congr_deriv (by norm_num; field_simp [hS] <;> ring)
  have HB := B_hasDeriv S0 d 0 hrad
  have HB₁ := ((S_hasDeriv S0 0).fun_mul hS₁).fun_div HB hBn
  change HasDerivAt (B₁ S0 d) _ 0 at HB₁
  have HB' : HasDerivAt (B₁ S0 d) (-1/(2*B S0 d 0)) 0 := by
    apply HB₁.congr_deriv
    norm_num [S,S₁,hBz]
    field_simp [hS,hBn] <;> ring
  have HF := (HB.fun_mul HB').div_const d
  change HasDerivAt (f₁ S0 d) _ 0 at HF
  have HF' : HasDerivAt (f₁ S0 d) (-1/(2*d)) 0 := by
    apply HF.congr_deriv
    rw [hBz]
    field_simp [hd,hBn] <;> ring
  let g (x : ℝ) := 1-(B₁ S0 d x)^2-(f₁ S0 d x)^2
  have hg : HasDerivAt g 0 0 := by
    have H := ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub (HB'.pow 2)).fun_sub (HF'.pow 2)
    change HasDerivAt g _ 0 at H
    exact H.congr_deriv (by simp [hBz,hfz])
  have hgn : g 0≠0 := by simp [g,hBz,hfz]
  have H := hg.sqrt hgn
  change HasDerivAt (Z₁ S0 d) _ 0 at H
  exact ⟨HB',HF',H.congr_deriv (zero_div _)⟩

theorem actual_meridian_deriv_deriv_zero (S0 d R : ℝ)
    (hd : d≠0) (h0 : 0<S0^2-d^2) (hR : 0<R)
    (hTube : ∀ u∈Ioo (-R) R, 0<S S0 u^2-d^2) :
    deriv (deriv (B S0 d)) 0 = -1/(2*B S0 d 0) ∧
    deriv (deriv (f S0 d)) 0 = -1/(2*d) ∧
    deriv (deriv (Z S0 d)) 0 = 0 := by
  have h0' : (0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR⟩
  have hN : ∀ᶠ x : ℝ in 𝓝 0, x∈Ioo (-R) R := isOpen_Ioo.mem_nhds h0'
  have hB : deriv (B S0 d)=ᶠ[𝓝 (0:ℝ)] B₁ S0 d :=
    hN.mono fun u hu => (B_hasDeriv S0 d u (hTube u hu)).deriv
  have hF : deriv (f S0 d)=ᶠ[𝓝 (0:ℝ)] f₁ S0 d :=
    hN.mono fun u hu => (f_hasDeriv S0 d u (hTube u hu) hd).deriv
  have hZ : deriv (Z S0 d)=ᶠ[𝓝 (0:ℝ)] Z₁ S0 d :=
    hN.mono fun u hu => (Z_hasDeriv S0 d R u hu hR hTube).deriv
  obtain ⟨HB,HF,HZ⟩ := actual_meridian_first_rates_second_derivatives S0 d hd h0
  exact ⟨hB.deriv_eq.trans HB.deriv,hF.deriv_eq.trans HF.deriv,hZ.deriv_eq.trans HZ.deriv⟩

#print axioms actual_meridian_first_rates_second_derivatives
#print axioms actual_meridian_deriv_deriv_zero
end
end SAQG.Sections.Gravity.QuietAnalyticMeridian

