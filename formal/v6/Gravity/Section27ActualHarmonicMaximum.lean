import Gravity.Section27CapIsothermalOperator
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.AbsMax

/-! Genuine local strong maximum principle and an exact comparison of
the manuscript Cartesian partial derivatives with Mathlib's complex
Euclidean Laplacian. No Green identity or energy premise is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Filter Topology Metric Complex InnerProductSpace Laplacian
namespace SAQG.Full.Gravity.ProductScreen

theorem actual_plane_harmonic_local_max_constant {f : ℂ→ℝ} {z : ℂ}
    (hf : HarmonicAt f z) (hm : IsLocalMax f z) :
    ∀ᶠ w in 𝓝 z,f w=f z := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hf.eventually
  obtain ⟨F,hF,hre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (fun w hw=>hball hw)
  let G := Complex.exp ∘ F
  have hd : ∀ᶠ w in 𝓝 z,DifferentiableAt ℂ G w := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact Complex.differentiableAt_exp.comp w ((hF w hw).differentiableAt)
  have he : (F z).re=f z := hre (mem_ball_self hr)
  have hmG : IsLocalMax (norm ∘ G) z := by
    change ∀ᶠ w in 𝓝 z,‖G w‖≤‖G z‖
    filter_upwards [hm,ball_mem_nhds z hr] with w hmW hw
    change ‖Complex.exp (F w)‖≤‖Complex.exp (F z)‖
    rw [Complex.norm_exp,Complex.norm_exp,(show (F w).re=f w from hre hw),he]
    exact Real.exp_le_exp.mpr hmW
  filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hmG,ball_mem_nhds z hr] with w h hw
  have H := congrArg (fun v : ℂ=>‖v‖) h
  change ‖Complex.exp (F w)‖=‖Complex.exp (F z)‖ at H
  rw [Complex.norm_exp,Complex.norm_exp,(show (F w).re=f w from hre hw),he] at H
  exact Real.exp_injective H

private def csAxis (i : Fin 2) : ℝ×ℝ := if i=0 then (1,0) else (0,1)

private theorem actual_shiftScreen_hasDerivAt (p : ℝ×ℝ) (i : Fin 2) :
    HasDerivAt (shiftScreen p i) (csAxis i) 0 := by
  fin_cases i
  · exact ((hasDerivAt_id' (0:ℝ)).const_add p.1).prodMk (hasDerivAt_const 0 p.2)
  · exact (hasDerivAt_const 0 p.1).prodMk ((hasDerivAt_id' (0:ℝ)).const_add p.2)

private theorem actual_shiftScreen_zero (p : ℝ×ℝ) (i : Fin 2) : shiftScreen p i 0=p := by
  fin_cases i <;> simp [shiftScreen]

private theorem actual_partial_screen_fderiv {f : (ℝ×ℝ)→ℝ} {p : ℝ×ℝ}
    (hf : DifferentiableAt ℝ f p) (i : Fin 2) :
    partialScreen f p i=fderiv ℝ f p (csAxis i) := by
  have h := hf.hasFDerivAt
  rw [←actual_shiftScreen_zero p i] at h
  have H := h.comp_hasDerivAt 0 (actual_shiftScreen_hasDerivAt p i)
  change deriv (f ∘ shiftScreen p i) 0 = _
  simpa only [actual_shiftScreen_zero] using H.deriv

private theorem actual_partial_screen_twice {f : (ℝ×ℝ)→ℝ} {p : ℝ×ℝ}
    (hf : ContDiffAt ℝ 2 f p) (i : Fin 2) :
    partialScreen (fun x=>partialScreen f x i) p i=
      fderiv ℝ (fderiv ℝ f) p (csAxis i) (csAxis i) := by
  have h : (fun x=>partialScreen f x i)=ᶠ[𝓝 p] (fun x=>fderiv ℝ f x (csAxis i)) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact actual_partial_screen_fderiv (hx.differentiableAt (by norm_num)) i
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiableAt (by norm_num)
  have hd' := hd.clm_apply (differentiableAt_const (c:=csAxis i))
  rw [actual_partial_screen_fderiv (hd'.congr_of_eventuallyEq h) i,h.fderiv_eq]
  rw [fderiv_clm_apply hd (differentiableAt_const (c:=csAxis i))]
  simp

/-- A pure change of the storage of the two real coordinates. The
standard complex Laplacian is exactly the printed sum of the two
actual real coordinate second derivatives wherever the height is C². -/
theorem actual_cartesian_laplacian_eq_complex {f : (ℝ×ℝ)→ℝ} (z : ℂ)
    (hf : ContDiffAt ℝ 2 f (Complex.equivRealProdCLM z)) :
    Δ (f ∘ Complex.equivRealProdCLM) z=capEuclideanLaplacian f (Complex.equivRealProdCLM z) := by
  let E := Complex.equivRealProdCLM
  have de := E.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (show E z ∈ (univ : Set (ℝ×ℝ)) from mem_univ _) 2
  simp only [preimage_univ,iteratedFDerivWithin_univ] at de
  change iteratedFDeriv ℝ 2 (f ∘ E) z =
    (iteratedFDeriv ℝ 2 f (E z)).compContinuousLinearMap (fun _=>E.toContinuousLinearMap) at de
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 (f ∘ E) z ![1,1]+iteratedFDeriv ℝ 2 (f ∘ E) z ![I,I]=_
  rw [de]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have e₀ : (fun i : Fin 2=>E (![1,1] i))=(fun _ : Fin 2=>csAxis 0) := by
    funext i
    fin_cases i <;> simp [E,csAxis]
  have e₁ : (fun i : Fin 2=>E (![I,I] i))=(fun _ : Fin 2=>csAxis 1) := by
    funext i
    fin_cases i <;> simp [E,csAxis]
  change iteratedFDeriv ℝ 2 f (E z) (fun i=>E (![1,1] i))+
    iteratedFDeriv ℝ 2 f (E z) (fun i=>E (![I,I] i))=_
  rw [e₀,e₁,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
  change _=partialScreen (fun x=>partialScreen f x 0) (E z) 0+
    partialScreen (fun x=>partialScreen f x 1) (E z) 1
  rw [actual_partial_screen_twice hf 0,actual_partial_screen_twice hf 1]

#print axioms actual_plane_harmonic_local_max_constant
#print axioms actual_cartesian_laplacian_eq_complex
end SAQG.Full.Gravity.ProductScreen
end
