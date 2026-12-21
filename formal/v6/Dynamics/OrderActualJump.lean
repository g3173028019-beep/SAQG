import Dynamics.OrderSchur
import Dynamics.OrderExponentialJump
import Dynamics.OrderSubordination

/-! The manuscript's integration subordinator comes from the actual
measured non-singleton guide. No fitted jump law or independent physical
load fluctuation is used. -/
noncomputable section
open Matrix MeasureTheory Set SAQG.Quantum
open scoped ENNReal Matrix
namespace SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem schurJumpRate_total_pos (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) : 0 < ∑ i, schurJumpRate S hR i := by
  let U : Matrix ι ι ℝ := hR.isHermitian.eigenvectorUnitary
  let b := schurGuideB S
  have hU : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
  have hb : Uᵀ *ᵥ b ≠ 0 := by
    intro h
    have h' := congrArg (fun u : ι→ℝ => U *ᵥ u) h
    change U *ᵥ (Uᵀ *ᵥ b)=U *ᵥ (0:ι→ℝ) at h'
    rw [mulVec_mulVec,hU,one_mulVec,mulVec_zero] at h'
    exact schurGuideB_nonzero_of_visible S hs h'
  have hc : ∃ i, (Uᵀ *ᵥ b) i ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  obtain ⟨i,hi⟩ := hc
  apply Finset.sum_pos' (fun k _ => schurJumpRate_nonneg S hR k)
  refine ⟨i,Finset.mem_univ _,?_⟩
  unfold schurJumpRate
  exact div_pos (sq_pos_of_ne_zero hi) (hR.eigenvalues_pos i)

def measuredJumpRates (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) : PositiveJumpRates ι where
  scale := hR.isHermitian.eigenvalues
  rate := schurJumpRate S hR
  scale_pos := hR.eigenvalues_pos
  rate_nonneg := schurJumpRate_nonneg S hR
  total_pos := schurJumpRate_total_pos S hR hs

def measuredTimeLaw (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t : ℝ) : Measure ℝ :=
  (measuredJumpRates S hR hs).timeLaw t

instance (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t : ℝ) : IsProbabilityMeasure (measuredTimeLaw S hR hs t) := by
  unfold measuredTimeLaw
  infer_instance

theorem measuredTimeLaw_laplace (S : SpectralPort ι) (hR : (schurGuideR S).PosDef)
    (hs : baseVisibleSpread S) (t l : ℝ) (ht : 0 ≤ t) (hl : 0 ≤ l) :
    (∫⁻ x, laplaceFactor l x ∂measuredTimeLaw S hR hs t) =
      ENNReal.ofReal (Real.exp (-t*((portResponse S.dynamics l)⁻¹-(portResponse S.dynamics 0)⁻¹))) := by
  unfold measuredTimeLaw
  rw [(measuredJumpRates S hR hs).timeLaw_laplace t l ht hl,
    reciprocalPort_positive_jump_formula S hR l hl]
  congr 2
  unfold measuredJumpRates
  ring

theorem measuredProperTime_conditional_order (S : SpectralPort ι)
    (hR : (schurGuideR S).PosDef) (hs : baseVisibleSpread S)
    (t u z : ℝ) (ht : 0 < t) (hu : 0 < u) (hz : 0 < z) :
    let mu := (measuredTimeLaw S hR hs t).prod (measuredTimeLaw S hR hs u)
    (∫ q, resolvedPairDamping z q ∂mu) < ∫ q, compliancePairDamping t u z q ∂mu := by
  intro mu
  exact positiveSubordination_conditional_strict _ _ t u z ht hu hz
    ((measuredJumpRates S hR hs).timeLaw_lower t)
    ((measuredJumpRates S hR hs).timeLaw_lower u)
    ((measuredJumpRates S hR hs).timeLaw_positive_jump t ht)

#print axioms schurJumpRate_total_pos
#print axioms measuredTimeLaw_laplace
#print axioms measuredProperTime_conditional_order
end SAQG.Full.Dynamics
