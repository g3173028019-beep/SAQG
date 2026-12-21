import Release.Section33ActualCubicCut

/-! The signed and positive cubic densities use the same physical fixed
cut and its unique high-energy determination. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 275
open Set Filter MeasureTheory Complex
open scoped ENNReal Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics 
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredRealBoundary
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MeasuredAllTimelike

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actualCutCoupling_measurable (S : SpectralPort ι) (F M x a b : ℝ) :
    Measurable (fun s=>tidalCoupling F s (fixedLip (clampedRepresentative S x a b) M (4*lowest S x) s)) := by
  let p := clampedRepresentative S x a b
  let lo := 4*lowest S x
  have hp : Measurable p := (actualClampedDensity_measurable S x a b).ennreal_toReal
  have hK := fixedLip_measurable p hp M lo
  have hC := Complex.continuous_ofReal.measurable
  have hS : Measurable (fun s : ℝ => (-(s:ℂ))) := (hC.comp measurable_id).neg
  have hH : Measurable (fun s => hLip F s (fixedLip p M lo s)) := 
    hK.div (measurable_const.mul hS)
  have hU : Measurable (fun s => uLip F s (fixedLip p M lo s)) :=
    (measurable_const.sub hH).div hS
  have hHsq := Complex.continuous_normSq.measurable.comp hH
  have hURe := Complex.continuous_re.measurable.comp hU
  have hUIm := Complex.continuous_im.measurable.comp hU
  exact (measurable_const.mul hHsq).mul ((measurable_const.mul (hURe.pow_const 2)).sub (hUIm.pow_const 2))

theorem actualSignedCutWeight_measurable (S : SpectralPort ι) (F M x a b : ℝ) :
    Measurable (actualSignedCutWeight S F M x a b) :=
  (actualCutCoupling_measurable S F M x a b).mul (halfDensity_measurable _
    (actualClampedDensity_measurable S x a b).ennreal_toReal _ _)

theorem actual_fixed_cut_matches_high (S : SpectralPort ι) (M x a b δ s : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S))
    (hlo : 4*lowest S x<s) (hhi : 16*MixedKernelLog.ceilingMass S (x+a+b)<s) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let U := MixedKernelLog.ceilingMass S (x+a+b)
    let K := fullLip Q (actualSamples S x a b) U M s
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    fixedLip p M lo s=K ∧
      halfDensity p M lo s=highClampedAbsorption S M x a b s/(2*Real.pi*Complex.normSq K) := by
  intro Q U K p lo
  have L₁ : Tendsto (fun ε : ℝ=>clampedComplex Q M (Boundary.denominator s ε 0)) (𝓝[>] 0) (𝓝 (fixedLip p M lo s)) :=
    (actual_fixed_lip S M x a b δ s hM hx ha hb hδ hg hv hd hlo).1
  have L₂ : Tendsto (fun ε : ℝ=>clampedComplex Q M (Boundary.denominator s ε 0)) (𝓝[>] 0) (𝓝 K) :=
    physical_full_high_lowerLip S M x a b δ s hx ha.le hb.le hδ hg hhi
  have E : fixedLip p M lo s=K := tendsto_nhds_unique L₁ L₂
  have hU : 0<U := by
    have hs : 0≤∑ i,S.mass i^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
    unfold U MixedKernelLog.ceilingMass
    linarith
  have hs0 : 0<s := by change 16*U<s at hhi; linarith
  refine ⟨E,?_⟩
  rw [halfDensity,ite_eq_left hlo,E,opticalOfLip]
  have I₀ : K.im = -(Real.pi*(M/(32*Real.pi^2))*highWeight U (actualSamples S x a b) s) :=
    fullLip_imaginary_exact Q (actualSamples S x a b) U M s hs0.ne'
  have W : -2*K.im = highClampedAbsorption S M x a b s := by
    rw [I₀]
    change -2*(-(Real.pi*(M/(32*Real.pi^2))*highWeight U (actualSamples S x a b) s)) =
      (2*Real.pi*(M/(32*Real.pi^2)))*highWeight U (actualSamples S x a b) s
    ring
  rw [W]

#print axioms actualCutCoupling_measurable
#print axioms actualSignedCutWeight_measurable
#print axioms actual_fixed_cut_matches_high
end SAQG.Release.Section33
