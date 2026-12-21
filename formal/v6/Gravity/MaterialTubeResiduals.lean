import Gravity.MaterialGramResiduals

/-! Recovery of the actual Gram residuals on a common open local product
tube, conditional on solving the three true raised acceleration rows and
on compatible initial data. This neither proves CK existence nor patches
the angular return. -/
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.constructorNameAsVariable false

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def sDirection : ℝ×P := (1,0)

private theorem sCurve_derivative (p : P) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (z,p)) (sDirection (P:=P)) t := by
  exact (hasDerivAt_id t).prodMk (hasDerivAt_const t p)

private theorem scalarPartial_sCurve {f : ℝ×P→ℝ} {p : P} {t : ℝ}
    (h : DifferentiableAt ℝ f (t,p)) :
    deriv (fun z => f (z,p)) t=scalarPartial f (sDirection (P:=P)) (t,p) :=
  (h.hasFDerivAt.comp_hasDerivAt t (sCurve_derivative p t)).deriv

private theorem scalarPartial_analytic' {f : ℝ×P→ℝ} {q : ℝ×P}
    (h : AnalyticAt ℝ f q) (u : ℝ×P) : AnalyticAt ℝ (scalarPartial f u) q := by
  let ev : ((ℝ×P)→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) u
  exact (ev.analyticAt (fderiv ℝ f q)).comp h.fderiv

private theorem induction_eqOn_tube {f : ℝ×P→ℝ} {a b : ℝ} {O : Set P}
    (ho : IsOpen O) (h : ∀ t∈Ioo a b, ∀ p∈O, f (t,p)=0) {t : ℝ} {p : P}
    (ht : t∈Ioo a b) (hp : p∈O) : f=ᶠ[𝓝 (t,p)] fun _ => 0 := by
  have hs : (Ioo a b ×ˢ O)∈𝓝 (t,p) := (isOpen_Ioo.prod ho).mem_nhds ⟨ht,hp⟩
  filter_upwards [hs] with q hq
  exact h q.1 hq.1 q.2 hq.2

private theorem inducedGram_analytic_on_tube (κ : ℝ) {F : ℝ×P→Laboratory}
    {U C : ℝ×P→SAQG.Quantum.CompactReference.M3} {q : ℝ×P}
    (h : AnalyticFieldAt F U C q) (u v : ℝ×P) :
    AnalyticAt ℝ (inducedGram κ F U C u v) q :=
  targetPair_analytic κ (targetVelocity_analytic h.lab h.compact h.inverse u)
    (targetVelocity_analytic h.lab h.compact h.inverse v)

/-- The true time, mixed, and one arbitrary spatial Gram residual vanish
throughout the local tube, not just at the initial time.  Quantification
over i,j gives all spatial components. -/
theorem recover_actual_Gram_on_tube (κ : ℝ) (F : ℝ×P→Laboratory)
    (U C : ℝ×P→SAQG.Quantum.CompactReference.M3)
    (g : (ℝ×P)→(ℝ×P)→(ℝ×P)→ℝ) (i j : ℝ×P)
    (a b t₀ : ℝ) (O : Set P) (ho : IsOpen O) (ht₀ : t₀∈Ioo a b)
    (hF : ∀ t∈Ioo a b, ∀ p∈O, AnalyticFieldAt F U C (t,p))
    (hg : ∀ t∈Ioo a b, ∀ p∈O, ∀ u v, AnalyticAt ℝ (g u v) (t,p))
    (hss : ∀ t∈Ioo a b, ∀ p∈O,
      targetPair κ (secondForm F U C sDirection sDirection (t,p))
        (targetVelocity F U C sDirection (t,p))=
        scalarPartial (g sDirection sDirection) sDirection (t,p)/2)
    (hsi : ∀ t∈Ioo a b, ∀ p∈O, ∀ u,
      targetPair κ (secondForm F U C sDirection sDirection (t,p))
        (targetVelocity F U C u (t,p))=prescribedAi g sDirection u (t,p))
    (hij : ∀ t∈Ioo a b, ∀ p∈O,
      let X := fun u => targetVelocity F U C u (t,p)
      let B := fun u v => secondForm F U C u v (t,p)
      2*targetPair κ (B sDirection sDirection) (B i j)=
        scalarPartial (prescribedAi g sDirection j) i (t,p)+
        scalarPartial (prescribedAi g sDirection i) j (t,p)-
        scalarPartial (scalarPartial (g i j) sDirection) sDirection (t,p)+
        2*targetPair κ (B sDirection i) (B sDirection j)+
        2*targetPair κ (targetCurvature (X sDirection) (X i) (X sDirection)) (X j))
    (hE0 : ∀ p∈O, ∀ u v, gramResidual κ F U C g u v (t₀,p)=0)
    (hE1 : ∀ p∈O, scalarPartial (gramResidual κ F U C g i j) sDirection (t₀,p)=0) :
    ∀ t∈Ioo a b, ∀ p∈O,
      gramResidual κ F U C g sDirection sDirection (t,p)=0 ∧
      (∀ u, gramResidual κ F U C g sDirection u (t,p)=0) ∧
      gramResidual κ F U C g i j (t,p)=0 := by
  let E := gramResidual κ F U C g
  have ha : ∀ t∈Ioo a b, ∀ p∈O, ∀ u v, AnalyticAt ℝ (E u v) (t,p) := by
    intro t ht p hp u v
    exact (inducedGram_analytic_on_tube κ (hF t ht p hp) u v).sub (hg t ht p hp u v)
  have hline (p : P) (hp : p∈O) (u v : ℝ×P) :
      DifferentiableOn ℝ (fun t => E u v (t,p)) (Ioo a b) := by
    intro t ht
    exact ((ha t ht p hp u v).differentiableAt.comp t (sCurve_derivative p t).differentiableAt).differentiableWithinAt
  have hR (t : ℝ) (ht : t∈Ioo a b) (p : P) (hp : p∈O) (u : ℝ×P) :=
    true_time_mixed_residuals κ (hF t ht p hp) g sDirection u
      (hg t ht p hp sDirection sDirection).differentiableAt
      (hg t ht p hp sDirection u).differentiableAt (hss t ht p hp) (hsi t ht p hp u)
  have hE_ss : ∀ t∈Ioo a b, ∀ p∈O, E sDirection sDirection (t,p)=0 := by
    intro t ht p hp
    apply recover_zero_from_first_deriv ht₀ (hline p hp sDirection sDirection) ?_ (hE0 p hp _ _) ht
    intro z hz
    rw [scalarPartial_sCurve (ha z hz p hp sDirection sDirection).differentiableAt]
    exact (hR z hz p hp sDirection).1
  have hE_si (u : ℝ×P) : ∀ t∈Ioo a b, ∀ p∈O, E sDirection u (t,p)=0 := by
    intro t ht p hp
    apply recover_zero_from_first_deriv ht₀ (hline p hp sDirection u) ?_ (hE0 p hp _ _) ht
    intro z hz
    rw [scalarPartial_sCurve (ha z hz p hp sDirection u).differentiableAt]
    rw [(hR z hz p hp u).2]
    have he := induction_eqOn_tube ho hE_ss hz hp
    have hD := he.fderiv_eq (𝕜:=ℝ)
    change fderiv ℝ (E sDirection sDirection) (z,p) u/2=0
    rw [hD,fderiv_const_apply]
    simp
  intro t ht p hp
  refine ⟨hE_ss t ht p hp,fun u=>hE_si u t ht p hp,?_⟩
  have he' (z : ℝ) (hz : z∈Ioo a b) :
      deriv (fun r => E i j (r,p)) =ᶠ[𝓝 z] fun r => scalarPartial (E i j) sDirection (r,p) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with r hr
    exact scalarPartial_sCurve (ha r hr p hp i j).differentiableAt
  have hD' : DifferentiableOn ℝ (deriv (fun r => E i j (r,p))) (Ioo a b) := by
    intro z hz
    have hdz := ((scalarPartial_analytic' (ha z hz p hp i j) sDirection).differentiableAt.comp z
      (sCurve_derivative p z).differentiableAt)
    exact (hdz.congr_of_eventuallyEq (he' z hz)).differentiableWithinAt
  have hD'' (z : ℝ) (hz : z∈Ioo a b) : deriv (deriv (fun r => E i j (r,p))) z=0 := by
    rw [(he' z hz).deriv_eq,scalarPartial_sCurve
      (scalarPartial_analytic' (ha z hz p hp i j) sDirection).differentiableAt]
    have of_zero (u v : ℝ×P) (he : ∀ t∈Ioo a b, ∀ p∈O, E u v (t,p)=0) :
        inducedGram κ F U C u v =ᶠ[𝓝 (z,p)] g u v :=
      (induction_eqOn_tube ho he hz hp).mono fun _ h0 => sub_eq_zero.mp h0
    exact true_spatial_residual_second κ (hF z hz p hp) g sDirection i j (hg z hz p hp i j)
      (of_zero _ _ hE_ss) (of_zero _ _ (hE_si i)) (of_zero _ _ (hE_si j)) (hij z hz p hp)
  have hD0 : deriv (fun r => E i j (r,p)) t₀=0 := by
    rw [scalarPartial_sCurve (ha t₀ ht₀ p hp i j).differentiableAt]
    exact hE1 p hp
  exact recover_zero_from_second_deriv ht₀ (hline p hp i j) hD' hD'' (hE0 p hp i j) hD0 ht

#print axioms recover_actual_Gram_on_tube

end
end SAQG.Sections.Gravity.MaterialGramConnection

