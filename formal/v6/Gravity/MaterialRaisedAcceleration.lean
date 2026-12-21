import Gravity.MaterialGramConnection

/-! Actual acceleration of a scalar moving curve in the left-logarithmic
frame. This is the type-safe equation behind the coordinate correction
needed by the literal mark acceleration identity. -/

open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1100000

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem targetVelocity_add (F : H→Laboratory) (U C : H→M3) (a b q : H) :
    targetVelocity F U C (a+b) q=targetVelocity F U C a q+targetVelocity F U C b q := by
  apply Prod.ext
  · funext i
    exact map_add (fderiv ℝ (fun x => F x i) q) a b
  · change C q*(fderiv ℝ U q (a+b))=
      C q*(fderiv ℝ U q a)+C q*(fderiv ℝ U q b)
    rw [map_add,Matrix.mul_add]

def ordinaryPathVelocity (F : H→Laboratory) (U C : H→M3) (X V : ℝ→H) (s : ℝ) : Tangent :=
  targetVelocity F U C (V s) (X s)

private theorem raw_linear_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : H→E} {X V : ℝ→H} {s : ℝ} {a : H}
    (h : AnalyticAt ℝ f (X s)) (hX : HasDerivAt X (V s) s) (hV : HasDerivAt V a s) :
    HasDerivAt (fun t => fderiv ℝ f (X t) (V t))
      (fderiv ℝ (fderiv ℝ f) (X s) (V s) (V s)+fderiv ℝ f (X s) a) s := by
  have hD := h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt s hX
  exact hD.clm_apply hV

private theorem flatSecond_ordinary (F : H→Laboratory) (U C : H→M3)
    {q v : H} {i : Fin 5} (h : AnalyticAt ℝ (fun z => F z i) q) :
    (secondForm F U C v v q).1 i=
      fderiv ℝ (fderiv ℝ (fun z => F z i)) q v v := by
  let ev : (H→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) v
  have he := (ev.hasFDerivAt.comp q h.fderiv.differentiableAt.hasFDerivAt).fderiv
  have hh := congrArg (fun L : H→L[ℝ]ℝ => L v) he
  exact hh

private theorem compactSecond_ordinary {U C : H→M3} {F : H→Laboratory} {q v : H}
    (hU : AnalyticAt ℝ U q) (hC : AnalyticAt ℝ C q)
    (hInv : ∀ᶠ z in 𝓝 q, C z*U z=1) :
    (secondForm F U C v v q).2=
      C q*(fderiv ℝ (fderiv ℝ U) q v v)-lieRate U C v q*lieRate U C v q := by
  have ht : HasDerivAt (straight q v) v 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
    change HasDerivAt (straight q v) (1 • v) 0 at h
    simpa only [one_smul] using h
  have hD := (lieRate_analytic hU hC v).differentiableAt.hasFDerivAt
  have hL : fderiv ℝ (lieRate U C v) q v=mixedLogRate U C v v q :=
    (hD.comp_hasDerivAt_of_eq 0 ht (by simp [straight])).deriv.symm
  change compactCovRate (lieRate U C v q) (lieRate U C v q) (fderiv ℝ (lieRate U C v) q v)=_
  rw [hL,genuine_mixed_log_rate U C q v v hU hC hInv]
  simp [compactCovRate,bracket]

/-- Actual path acceleration \(\nabla_s X_s\) in five Cartesian
coordinates and the body frame.  The compact connection half-bracket has
zero self term and the mixed connection nevertheless supplies the full
covariant field second form. -/
theorem actual_path_acceleration (F : H→Laboratory) (U C : H→M3)
    {X V : ℝ→H} {s : ℝ} {a : H}
    (hF : ∀ i, AnalyticAt ℝ (fun q => F q i) (X s))
    (hU : AnalyticAt ℝ U (X s)) (hC : AnalyticAt ℝ C (X s))
    (hInv : ∀ᶠ q in 𝓝 (X s), C q*U q=1)
    (hX : HasDerivAt X (V s) s) (hV : HasDerivAt V a s) :
    let W := ordinaryPathVelocity F U C X V
    let A := targetVelocity F U C a (X s)+secondForm F U C (V s) (V s) (X s)
    (∀ i, HasDerivAt (fun t => (W t).1 i) (A.1 i) s) ∧
    HasDerivAt (fun t => (W t).2) (A.2) s := by
  dsimp only
  constructor
  · intro i
    have hf := raw_linear_rate (hF i) hX hV
    change HasDerivAt (fun t => (ordinaryPathVelocity F U C X V t).1 i) _ s at hf
    change HasDerivAt (fun t => (ordinaryPathVelocity F U C X V t).1 i)
      ((fderiv ℝ (fun z=>F z i) (X s)) a+
        (secondForm F U C (V s) (V s) (X s)).1 i) s
    rw [flatSecond_ordinary F U C (hF i),add_comm]
    exact hf
  · have huv := hU.differentiableAt.hasFDerivAt.comp_hasDerivAt s hX
    have hcv := hC.differentiableAt.hasFDerivAt.comp_hasDerivAt s hX
    have hD := raw_linear_rate hU hX hV
    have he : ∀ᶠ t in 𝓝 s, C (X t)*U (X t)=1 := hX.continuousAt.tendsto.eventually hInv
    have hI : U (X s)*C (X s)=1 := mul_eq_one_comm.mp hInv.self_of_nhds
    have hc := actual_left_log_rate huv hcv hD he hI
    have hh : C (X s)*(fderiv ℝ (fderiv ℝ U) (X s) (V s) (V s)+fderiv ℝ U (X s) a)-
        (C (X s)*fderiv ℝ U (X s) (V s))*(C (X s)*fderiv ℝ U (X s) (V s))=
        (targetVelocity F U C a (X s)+secondForm F U C (V s) (V s) (X s)).2 := by
      change _=C (X s)*fderiv ℝ U (X s) a+(secondForm F U C (V s) (V s) (X s)).2
      rw [compactSecond_ordinary hU hC hInv]
      unfold lieRate directionalRate
      rw [Matrix.mul_add]
      abel
    simp only [Function.comp_apply] at hc
    erw [hh] at hc
    exact hc

/-- If a local chart can lift the actual ambient connection second form
to its coordinate tangent, its covariant acceleration is the pushforward
of raw coordinate acceleration plus precisely that correction. -/
theorem chart_correction_pushforward (F : H→Laboratory) (U C : H→M3) (q a v G : H)
    (hG : targetVelocity F U C G q=secondForm F U C v v q) :
    targetVelocity F U C (a+G) q=
      targetVelocity F U C a q+secondForm F U C v v q := by
  rw [targetVelocity_add,hG]

end

#print axioms actual_path_acceleration
#print axioms chart_correction_pushforward

end
end SAQG.Sections.Gravity.MaterialGramConnection

