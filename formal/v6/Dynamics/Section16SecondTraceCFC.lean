import Dynamics.Section16SecondTraceHermite
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.NhdsWithin

/-! First derivatives of arbitrary C¹ *matrix functional calculus* along
real symmetric affine paths, by matching the first jets only at the
current finite spectrum. Used for §16 both with φ and with φ′. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open scoped Matrix Matrix.Norms.L2Operator Polynomial Topology
open Filter Set Matrix Polynomial
namespace SAQG.Full.Dynamics.Section16SecondTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℝ

noncomputable def polynomialRate (P : ℝ[X]) (A H : M) : M :=
  ∑ n∈Finset.range (P.natDegree+1), P.coeff n •
    ∑ j∈Finset.range n, A^(n.pred-j)*H*A^j

theorem polynomial_affine_hasDerivAt (P : ℝ[X]) (X H : M) (c : ℝ) :
    HasDerivAt (fun d : ℝ => aeval (X+d • H) P) (polynomialRate P (X+c • H) H) c := by
  have hA : HasDerivAt (fun d : ℝ => X+d • H) H c := by
    simpa using ((hasDerivAt_id c).smul_const H).const_add X
  have he (d : ℝ) : aeval (X+d • H) P=
      ∑ n∈Finset.range (P.natDegree+1), P.coeff n • (X+d • H)^n :=
    aeval_eq_sum_range _
  simp only [he,polynomialRate]
  exact HasDerivAt.fun_sum fun n _ => (hA.fun_pow' n).const_smul (P.coeff n)

private theorem continuous_cfc_affine (f : ℝ → ℝ) (hf : Continuous f) (X H : M)
    (hh : ∀ d : ℝ, (X+d • H).IsHermitian) :
    Continuous (fun d : ℝ => cfc f (X+d • H)) := by
  have hA : Continuous (fun d : ℝ => X+d • H) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hA.cfc_of_mem_nhdsSet (s := univ) f (by simp)
    (fun d => (hh d).isSelfAdjoint) hf.continuousOn

theorem cfc_affine_hasDeriv_of_first_jets (f f₁ : ℝ → ℝ) (X H : M) (c : ℝ)
    (hf : Continuous f) (hfD : ∀ x, HasDerivAt f (f₁ x) x)
    (hh : ∀ d : ℝ, (X+d • H).IsHermitian) (P : ℝ[X])
    (hP₀ : ∀ x ∈ spectrum ℝ (X+c • H), P.eval x=f x)
    (hP₁ : ∀ x ∈ spectrum ℝ (X+c • H), P.derivative.eval x=f₁ x) :
    HasDerivAt (fun d : ℝ => cfc f (X+d • H)) (polynomialRate P (X+c • H) H) c := by
  classical
  let A (d : ℝ) := X+d • H
  let s := Finset.univ.image (hh c).eigenvalues
  have hSpec (x : ℝ) : x ∈ s ↔ x ∈ spectrum ℝ (A c) := by
    rw [(hh c).spectrum_real_eq_range_eigenvalues]
    simp [s]
  let r (x : ℝ) := f x-P.eval x
  have hrc : Continuous r := hf.sub P.continuous
  have hr₀ (x : ℝ) (hx : x∈s) : r x=0 := by
    change f x-P.eval x=0
    rw [hP₀ x ((hSpec x).mp hx),sub_self]
  have hr₁ (x : ℝ) (hx : x∈s) : HasDerivAt r 0 x := by
    have hr := (hfD x).fun_sub (P.hasDerivAt x)
    rw [hP₁ x ((hSpec x).mp hx),sub_self] at hr
    exact hr
  obtain ⟨g,hg,hg₀,hFactor⟩ := residual_first_jets_factor s r hrc hr₀ hr₁
  let N := nodePolynomial s
  have hN0 : aeval (A c) N=0 := by
    rw [←cfc_polynomial N (A c) (hh c).isSelfAdjoint]
    calc
      _ = cfc (fun _ : ℝ => 0) (A c) := cfc_congr fun x hx =>
        nodePolynomial_eval_zero s x ((hSpec x).mpr hx)
      _ = 0 := cfc_const_zero ℝ (A c)
  have hG0 : cfc g (A c)=0 := by
    calc
      _ = cfc (fun _ : ℝ => 0) (A c) := cfc_congr fun x hx =>
        hg₀ x ((hSpec x).mpr hx)
      _ = 0 := cfc_const_zero ℝ (A c)
  have hEq (d : ℝ) : cfc f (A d)-aeval (A d) P = aeval (A d) N*cfc g (A d) := by
    calc
      _ = cfc r (A d) := by
        have h := cfc_sub f P.eval (A d) hf.continuousOn P.continuous.continuousOn
        rw [cfc_polynomial P (A d) (hh d).isSelfAdjoint] at h
        exact h.symm
      _ = cfc (fun x : ℝ => N.eval x*g x) (A d) :=
        cfc_congr fun x _ => hFactor x
      _ = _ := by
        rw [cfc_mul N.eval g (A d) N.continuous.continuousOn hg.continuousOn,
          cfc_polynomial N (A d) (hh d).isSelfAdjoint]
  have hNd : HasDerivAt (fun d : ℝ => aeval (A d) N) (polynomialRate N (A c) H) c :=
    polynomial_affine_hasDerivAt N X H c
  have hR : HasDerivAt (fun d : ℝ => aeval (A d) N*cfc g (A d)) 0 c := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hN := hNd.tendsto_slope_zero
    have hG : Tendsto (fun t : ℝ => cfc g (A (c+t))) (𝓝[≠] (0:ℝ)) (𝓝 (0:M)) := by
      have hL : Continuous (fun t : ℝ => c+t) := continuous_const.add continuous_id
      have hCG := (continuous_cfc_affine g hg X H hh).tendsto c
      have hG' : Tendsto (fun t : ℝ => cfc g (A (c+t))) (𝓝 0) (𝓝 (cfc g (A c))) :=
        hCG.comp (show Tendsto (fun t : ℝ => c+t) (𝓝 0) (𝓝 c) by simpa using hL.tendsto 0)
      rw [hG0] at hG'
      exact hG'.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
    have hMul := hN.mul hG
    simpa only [hN0,hG0,zero_mul,mul_zero,sub_zero,smul_mul_assoc] using hMul
  have h := (polynomial_affine_hasDerivAt P X H c).add hR
  have he : (fun d : ℝ => aeval (A d) P+aeval (A d) N*cfc g (A d)) = fun d => cfc f (A d) := by
    funext d
    rw [←hEq]
    abel
  change HasDerivAt (fun d : ℝ => cfc f (A d)) _ c
  change HasDerivAt (fun d : ℝ => aeval (A d) P+aeval (A d) N*cfc g (A d)) _ c at h
  rw [he,add_zero] at h
  exact h

#print axioms polynomial_affine_hasDerivAt
#print axioms cfc_affine_hasDeriv_of_first_jets
end SAQG.Full.Dynamics.Section16SecondTrace
