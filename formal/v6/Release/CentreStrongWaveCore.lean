import Release.CentreGeneratorLimit
import Release.CentreWeightedSquare

/-! Strong fixed-momentum wave equation on the squared resolvent range.
This is the positive-frequency Hilbert-space evolution, not a claim
about retarded support for the curved-space fibre Green operator. -/
namespace SAQG.Release.CentreUnitaryCutoff
open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cutoff_second_derivative_on_resolvent_square
    (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (hs : spectrum ℝ R ⊆ Icc 0 1)
    (hd : DenseRange R) (p : ℝ) (V : ℝ→H ≃ₗᵢ[ℂ] H)
    (hV : ∀ t x, Tendsto (fun n => cutoffEvolution R p (cutoffMesh n) t x) atTop (𝓝 (V t x)))
    (x : H) (t₀ : ℝ) :
    HasDerivAt (fun t => deriv (fun s => V s (R (R x))) t)
      (-(V t₀ (R x + ((p:ℂ)^2-1) • R (R x)))) t₀ := by
  let W := weightedFrequencyOp R p
  have hcomm : W (R x) = R (W x) :=
    congrArg (fun f : H→L[ℂ]H => f x) (weightedFrequencyOp_commute R hR p)
  have hpoly : W (W x) = R x + ((p:ℂ)^2-1) • R (R x) := by
    have h := congrArg (fun f : H→L[ℂ]H => f x) (weightedFrequencyOp_square R hR hs p)
    simpa only [W,pow_two,mul_apply_eq_comp,add_apply,smul_apply] using h
  have hfirst : (fun t => deriv (fun s => V s (R (R x))) t) =
      fun t => (-Complex.I) • V t (R (W x)) := by
    funext t
    have h := (cutoff_generator_on_resolvent_range R hR hs hd p V hV (R x) t).deriv
    exact h.trans (congrArg (fun z => (-Complex.I) • V t z) hcomm)
  rw [hfirst]
  have h := (cutoff_generator_on_resolvent_range R hR hs hd p V hV (W x) t₀).const_smul (-Complex.I)
  change HasDerivAt _ ((-Complex.I) • ((-Complex.I) • V t₀ (W (W x)))) t₀ at h
  rw [smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul,hpoly] at h
  exact h

#print axioms cutoff_second_derivative_on_resolvent_square
end
end SAQG.Release.CentreUnitaryCutoff
