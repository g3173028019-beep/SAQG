import Release.CentreCfcCutoff
import Release.CentreGeneratorSymbol

/-! Weighted cutoff generators converge in operator norm on the
physical mass resolvent. This is the controlled derivative symbol,
not an identification of retarded propagation. -/
namespace SAQG.Release.CentreUnitaryCutoff
open ContinuousLinearMap Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def regularFrequencyOp (R : H→L[ℂ]H) (p ε : ℝ) : H→L[ℂ]H :=
  cfc (fun w : ℂ => (centreFrequency p ε w.re : ℂ)) R

def weightedFrequencyOp (R : H→L[ℂ]H) (p : ℝ) : H→L[ℂ]H :=
  cfc (fun w : ℂ => (boundedGenerator p w.re : ℂ)) R

theorem centreFrequency_scalar_continuous (p ε : ℝ) (hε : 0<ε) :
    Continuous (centreFrequency p ε) := by
  unfold centreFrequency
  have hm : Continuous (fun r : ℝ => max r ε) := continuous_id.max continuous_const
  exact Real.continuous_sqrt.comp
    ((continuous_const.add (hm.inv₀ (fun r => (hε.trans_le (le_max_right r ε)).ne'))).sub
      continuous_const)

theorem weightedFrequencyOp_estimate (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (p ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    ‖regularFrequencyOp R p ε*R-weightedFrequencyOp R p‖ ≤
      2*Real.sqrt ((p^2+1)*ε) := by
  let f : ℂ→ℂ := fun w => (centreFrequency p ε w.re : ℂ)
  let g : ℂ→ℂ := fun w => (boundedGenerator p w.re : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp
    ((centreFrequency_scalar_continuous p ε hε).comp Complex.continuous_re)
  have hg : Continuous g := Complex.continuous_ofReal.comp
    ((boundedGenerator_continuous p).comp Complex.continuous_re)
  have E : cfc (fun w : ℂ => f w*w-g w) R =
      regularFrequencyOp R p ε*R-weightedFrequencyOp R p := by
    rw [cfc_sub (fun w : ℂ => f w*w) g R (hf.mul continuous_id).continuousOn hg.continuousOn,
      cfc_mul f (fun w : ℂ => w) R hf.continuousOn continuous_id.continuousOn,
      cfc_id' ℂ R (ha:=hR.isStarNormal)]
    rfl
  rw [←E]
  apply norm_cfc_le (by positivity)
  intro w hw
  have hw' : w∈(algebraMap ℝ ℂ) '' spectrum ℝ R := by
    rwa [hR.spectrumRestricts.algebraMap_image]
  obtain ⟨r,hr,rfl⟩ := hw'
  change ‖(centreFrequency p ε ((r:ℂ).re):ℂ)*(r:ℂ) -
    (boundedGenerator p ((r:ℂ).re):ℂ)‖≤_
  rw [Complex.ofReal_re,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,mul_comm (centreFrequency p ε r) r]
  exact weighted_centreGenerator_cutoff p ε r hε hε1 (hs hr).1 (hs hr).2

#print axioms weightedFrequencyOp_estimate
end
end SAQG.Release.CentreUnitaryCutoff
