import Gravity.Section27Metric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Derivative bridge for the genuine transverse chart. At a C² real
metric entry the actual shifted-coordinate mixed derivatives commute,
by the real Fréchet symmetry theorem. This is not an assumed tensor
identity. It also shows regularity of the construction's true partials. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace SAQG.Full.Gravity.ProductScreen

def screenAxis (i : SIndices) : ℝ×ℝ := if i=0 then (1,0) else (0,1)

theorem shift_screen_is_affine (q : ℝ×ℝ) (i : SIndices) (t : ℝ) :
    shiftScreen q i t=q+t • screenAxis i := by
  fin_cases i <;> ext <;> simp [shiftScreen,screenAxis,Fin.ext_iff,smul_eq_mul]

theorem actual_partial_screen_eq_fderiv (f : (ℝ×ℝ)→ℝ) (q : ℝ×ℝ)
    (i : SIndices) (h : DifferentiableAt ℝ f q) :
    partialScreen f q i=fderiv ℝ f q (screenAxis i) := by
  have hh : HasDerivAt (fun t : ℝ=>t) 1 0 := hasDerivAt_id 0
  have hp : HasDerivAt (fun t : ℝ=>q+t • screenAxis i) (screenAxis i) 0 := by
    simpa only [one_smul] using HasDerivAt.const_add q (hh.smul_const (screenAxis i))
  have hq : q=(fun t : ℝ=>q+t • screenAxis i) 0 := by simp
  have hz := HasFDerivAt.comp_hasDerivAt_of_eq 0 h.hasFDerivAt hp hq
  simp_rw [partialScreen,shift_screen_is_affine]
  change deriv (f ∘ (fun t=>q+t • screenAxis i)) 0=fderiv ℝ f q (screenAxis i)
  exact hz.deriv

theorem actual_C2_first_partial_differentiable (f : (ℝ×ℝ)→ℝ)
    (hf : ContDiff ℝ 2 f) (q : ℝ×ℝ) (i : SIndices) :
    DifferentiableAt ℝ (fun x=>partialScreen f x i) q := by
  have hC : (fun x=>partialScreen f x i)=(fun x=>fderiv ℝ f x (screenAxis i)) :=
    funext fun x=>actual_partial_screen_eq_fderiv f x i
      (hf.differentiable (by norm_num : (2:WithTop ℕ∞)≠0) x)
  rw [hC]
  have hh := ((hf.contDiffAt (x:=q)).fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  exact hh.clm_apply (differentiableAt_const (screenAxis i))

theorem actual_C2_screen_mixed_commute (f : (ℝ×ℝ)→ℝ)
    (hf : ContDiff ℝ 2 f) (q : ℝ×ℝ) (i j : SIndices) :
    partialScreen (fun x=>partialScreen f x j) q i=
      partialScreen (fun x=>partialScreen f x i) q j := by
  let D := fderiv ℝ (fderiv ℝ f) q
  have hC (k : SIndices) : (fun x=>partialScreen f x k)=(fun x=>fderiv ℝ f x (screenAxis k)) :=
    funext fun x=>actual_partial_screen_eq_fderiv f x k
      (hf.differentiable (by norm_num : (2:WithTop ℕ∞)≠0) x)
  have hH := ((hf.contDiffAt (x:=q)).fderiv_right (m:=1) (by decide)).differentiableAt
    (by decide) |>.hasFDerivAt
  have hc (k : SIndices) :
      HasFDerivAt (fun x=>fderiv ℝ f x (screenAxis k)) (D.flip (screenAxis k)) q := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using
      hH.clm_apply (hasFDerivAt_const (screenAxis k) q)
  have hh (k l : SIndices) :
      partialScreen (fun x=>partialScreen f x l) q k=D (screenAxis k) (screenAxis l) := by
    rw [hC l,actual_partial_screen_eq_fderiv _ _ _ (hc l).differentiableAt,(hc l).fderiv] <;> rfl
  rw [hh i j,hh j i]
  exact hf.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    (screenAxis i) (screenAxis j)

#print axioms actual_partial_screen_eq_fderiv
#print axioms actual_C2_first_partial_differentiable
#print axioms actual_C2_screen_mixed_commute
end SAQG.Full.Gravity.ProductScreen
