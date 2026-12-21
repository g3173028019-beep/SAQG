import Foundation.WessZuminoBox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A genuine Euclidean radial primitive for a C¹ top density:
the vector field with ith component ∫₀¹ t² xᵢ f(tx)dt has
divergence f. This is a local analytic input for the S³ integer
period proof; it is not an integer mapping degree theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def wzRadialKernel (f : Space3 → ℝ) (i : Fin 3) (x : Space3) (t : ℝ) : ℝ :=
  t^2*x i*f (t • x)

noncomputable def wzRadialKernelLinear (f : Space3 → ℝ) (i : Fin 3) (x : Space3) (t : ℝ) :
    Space3 →L[ℝ] ℝ :=
  (t^2*f (t • x)) • ContinuousLinearMap.proj i +
    (t^3*x i) • fderiv ℝ f (t • x)

theorem wzRadialKernel_hasFDerivAt (f : Space3 → ℝ) (hf : ContDiff ℝ 1 f)
    (i : Fin 3) (x : Space3) (t : ℝ) :
    HasFDerivAt (fun y => wzRadialKernel f i y t) (wzRadialKernelLinear f i x t) x := by
  let L : Space3 →L[ℝ] Space3 := t • ContinuousLinearMap.id ℝ Space3
  have hF := ((hf.differentiable (by decide) (t • x)).hasFDerivAt).comp x L.hasFDerivAt
  have hP := (ContinuousLinearMap.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h := (hP.const_mul (t^2)).mul hF
  convert h using 1
  · funext y
    rfl
  · apply ContinuousLinearMap.ext
    intro y
    have he : fderiv ℝ f (t • x) (t • y) = t*fderiv ℝ f (t • x) y := by
      rw [map_smul]
      rfl
    change (t^2*f (t • x))*y i+(t^3*x i)*fderiv ℝ f (t • x) y =
      (t^2*x i)*fderiv ℝ f (t • x) (t • y)+f (t • x)*(t^2*y i)
    rw [he]
    ring

theorem wzRadialKernel_continuous (f : Space3 → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (fun p : Space3 × ℝ => wzRadialKernel f i p.1 p.2) :=
  (((continuous_snd.pow 2).mul ((continuous_apply i).comp continuous_fst)).mul
    (hf.continuous.comp (continuous_snd.smul continuous_fst)))

theorem wzRadialKernelLinear_continuous (f : Space3 → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (fun p : Space3 × ℝ => wzRadialKernelLinear f i p.1 p.2) := by
  have hu : Continuous (fun p : Space3 × ℝ => p.2 • p.1) :=
    continuous_snd.smul continuous_fst
  have hA : Continuous (fun p : Space3 × ℝ => (p.2)^2*f (p.2 • p.1)) :=
    (continuous_snd.pow 2).mul (hf.continuous.comp hu)
  have hB : Continuous (fun p : Space3 × ℝ => p.2^3*p.1 i) :=
    (continuous_snd.pow 3).mul ((continuous_apply i).comp continuous_fst)
  exact (hA.smul continuous_const).add
    (hB.smul ((hf.continuous_fderiv (by decide)).comp hu))

noncomputable def wzRadialPotential (f : Space3 → ℝ) (i : Fin 3) (x : Space3) : ℝ :=
  ∫ t in Icc (0:ℝ) 1, wzRadialKernel f i x t

theorem wzRadialPotential_hasFDerivAt (f : Space3 → ℝ) (hf : ContDiff ℝ 1 f)
    (i : Fin 3) (x : Space3) :
    HasFDerivAt (wzRadialPotential f i)
      (∫ t in Icc (0:ℝ) 1, wzRadialKernelLinear f i x t) x := by
  have hF₁ : ContinuousOn (fun p : Space3 × ℝ => wzRadialKernel f i p.1 p.2)
      (univ ×ˢ Icc (0:ℝ) 1) := (wzRadialKernel_continuous f hf i).continuousOn
  have hF₃ : ContinuousOn (fun p : Space3 × ℝ => wzRadialKernelLinear f i p.1 p.2)
      (univ ×ˢ Icc (0:ℝ) 1) := (wzRadialKernelLinear_continuous f hf i).continuousOn
  have hF₂ (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      DifferentiableOn ℝ (fun x => wzRadialKernel f i x t) univ :=
    fun y _ => (wzRadialKernel_hasFDerivAt f hf i y t).differentiableAt.differentiableWithinAt
  have h : (fun p : Space3 × ℝ => fderiv ℝ (fun y => wzRadialKernel f i y p.2) p.1) =
      fun p => wzRadialKernelLinear f i p.1 p.2 := by
    funext p
    exact (wzRadialKernel_hasFDerivAt f hf i p.1 p.2).fderiv
  have hF₃' : ContinuousOn
      (fun p : Space3 × ℝ => fderiv ℝ (fun y => wzRadialKernel f i y p.2) p.1)
      (univ ×ˢ Icc (0:ℝ) 1) := h.symm ▸ hF₃
  have hK := hasFDerivAt_integral_of_continuousOn_fderiv (μ := (volume : Measure ℝ))
    (x₀ := x) (u := univ) (k := Icc (0:ℝ) 1) (s := Icc (0:ℝ) 1)
    (F := wzRadialKernel f i) Filter.univ_mem isCompact_Icc measurableSet_Icc
    (measure_Icc_lt_top.ne) Subset.rfl hF₁ hF₂ hF₃'
  have he : (fun t => fderiv ℝ (fun y => wzRadialKernel f i y t) x) =
      fun t => wzRadialKernelLinear f i x t := by
    funext t
    exact (wzRadialKernel_hasFDerivAt f hf i x t).fderiv
  rw [he] at hK
  exact hK

theorem wzRadialKernelLinear_trace (f : Space3 → ℝ) (x : Space3) (t : ℝ) :
    (∑ i : Fin 3, wzRadialKernelLinear f i x t (spaceBasis i)) =
      (3*t^2)*f (t • x) + t^3*fderiv ℝ f (t • x) x := by
  let L := fderiv ℝ f (t • x)
  have hx : (∑ i : Fin 3, x i • spaceBasis i) = x := by
    funext j
    simp [spaceBasis,Finset.sum_apply,Pi.single_apply]
  have hX : (∑ i : Fin 3, x i*L (spaceBasis i)) = L x := by
    calc
      _ = L (∑ i : Fin 3, x i • spaceBasis i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [map_smul]; rfl)
      _ = L x := congrArg L hx
  have he (i : Fin 3) : wzRadialKernelLinear f i x t (spaceBasis i) =
      t^2*f (t • x)+(t^3*x i)*L (spaceBasis i) := by
    change (t^2*f (t • x))*(spaceBasis i i)+(t^3*x i)*L (spaceBasis i) = _
    simp [spaceBasis]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have hY : (∑ i : Fin 3, (t^3*x i)*L (spaceBasis i)) = t^3*L x := by
    rw [← hX,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hY]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem wzRadialBoundary_hasDerivAt (f : Space3 → ℝ) (hf : ContDiff ℝ 1 f) (x : Space3) (t : ℝ) :
    HasDerivAt (fun s => s^3*f (s • x))
      ((3*t^2)*f (t • x)+t^3*fderiv ℝ f (t • x) x) t := by
  have hx := ((hasDerivAt_id t).smul_const x)
  have hF := ((hf.differentiable (by decide) (t • x)).hasFDerivAt).comp_hasDerivAt t hx
  have h := ((hasDerivAt_id t).pow 3).mul hF
  convert h using 1
  · rfl
  · simp [id_eq,one_smul,mul_one]

theorem wzRadialPotential_divergence (f : Space3 → ℝ) (hf : ContDiff ℝ 1 f)
    (x : Space3) :
    (∑ i : Fin 3, fderiv ℝ (wzRadialPotential f i) x (spaceBasis i)) = f x := by
  have hR (i : Fin 3) :
      fderiv ℝ (wzRadialPotential f i) x (spaceBasis i) =
      ∫ t in Icc (0:ℝ) 1, wzRadialKernelLinear f i x t (spaceBasis i) := by
    rw [(wzRadialPotential_hasFDerivAt f hf i x).fderiv]
    let L : (Space3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (spaceBasis i)
    have hC := (wzRadialKernelLinear_continuous f hf i).comp
      (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (x,t)))
    have hi : Integrable (fun t => wzRadialKernelLinear f i x t) (volume.restrict (Icc (0:ℝ) 1)) :=
      hC.continuousOn.integrableOn_compact isCompact_Icc
    exact (L.integral_comp_comm hi).symm
  have hC (i : Fin 3) : Continuous (fun t : ℝ => wzRadialKernelLinear f i x t (spaceBasis i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (spaceBasis i)).continuous.comp
      ((wzRadialKernelLinear_continuous f hf i).comp (continuous_const.prodMk continuous_id))
  simp_rw [hR]
  rw [← integral_finsetSum]
  · simp_rw [wzRadialKernelLinear_trace]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    have H (t : ℝ) : HasDerivAt (fun s => s^3*f (s • x))
        ((3*t^2)*f (t • x)+t^3*fderiv ℝ f (t • x) x) t := wzRadialBoundary_hasDerivAt f hf x t
    have hK : Continuous (fun t : ℝ => (3*t^2)*f (t • x)+t^3*fderiv ℝ f (t • x) x) := by
      have hU : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
      have hD := (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp
        ((hf.continuous_fderiv (by decide)).comp hU)
      exact (((continuous_const.mul (continuous_id.pow 2)).mul (hf.continuous.comp hU)).add
        ((continuous_id.pow 3).mul hD))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t) (hK.intervalIntegrable 0 1)]
    simp
  · exact fun i _ => (hC i).continuousOn.integrableOn_compact isCompact_Icc

end SAQG.Foundation.WessZumino
