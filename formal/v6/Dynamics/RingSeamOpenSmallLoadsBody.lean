import Dynamics.RingSeamOpenFamily

/-! Source's open family on the original, nonzero positive-load
single-measured-level physical branch. Also exposes the quantified
neighborhood into which perturbations of the same measured heat law fit. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

private theorem scale_deriv (f : ℝ → ℝ) (hf : Differentiable ℝ f) (c : ℝ) :
    deriv (fun u => c*f u) = fun u => c*deriv f u :=
  funext (fun u => ((hf u).hasDerivAt.const_mul c).deriv)

theorem actual_singleStation_open_from_weak_seed
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x)
    (hseed : let m := singleLoadedBaseMass S x
             let hm := singleLoadedBaseMass_pos S x hx
             let D := seamLogDensity (kineticPairHeat m hm) 1
             ∃ u₀ : ℝ, deriv D u₀ = 0 ∧ 0 < deriv (deriv D) u₀) :
    ∃ a₀ b₀ η : ℝ, a₀ < b₀ ∧ 0 < η ∧
      ∀ a b : ℝ, ∀ ha : 0 < a, ∀ hb : 0 < b, a < η → b < η →
      let P := singleAxialLoadedHeat S x a b ha hb
      let J := seamLogDensity P 1
      ∃ u ∈ Ioo a₀ b₀, deriv J u = 0 ∧ 0 < deriv (deriv J) u ∧
        ∀ v ∈ Icc a₀ b₀, v ≠ u → J u < J v := by
  let m := singleLoadedBaseMass S x
  have hm : 0 < m := singleLoadedBaseMass_pos S x hx
  obtain ⟨u₀,hstat,hcurv⟩ := hseed
  obtain ⟨a₀,b₀,ε,ha₀,hb₀,hε,hStable⟩ := seam_nondegenerate_local_persistence
    (kineticPairHeat m hm) 1 u₀ (m^2/2) one_pos (by positivity) hstat hcurv
  let η := ε*m^2/8
  have hη : 0 < η := by unfold η; positivity
  refine ⟨a₀,b₀,η,ha₀.trans hb₀,hη,?_⟩
  intro a b ha hb ha' hb' P J
  let c := 1/(a*b)
  have hc : 0 < c := by unfold c; positivity
  let Q := seamHeatScale P c hc
  let K := seamLogDensity Q 1
  have hε' : (a+b)*(2/m^2) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hm 2)).2
    unfold η at ha' hb'
    nlinarith
  have hNear : seamHeatDistanceBound Q (kineticPairHeat m hm) (m^2/2) ε := by
    have H := actual_singleStation_normalizedHeat_close S x a b hx ha hb
    intro t ht
    exact (H t ht).trans (mul_le_mul_of_nonneg_right hε' (Real.exp_pos _).le)
  obtain ⟨u,hu,hzero,hpos,hmin⟩ := hStable Q hNear
  have hScale : K = fun u => c*J u := funext (fun u => seamLogDensity_scale P c 1 u hc)
  have hDJ : Differentiable ℝ J := fun u => (seamLogDensity_hasDeriv P 1 u one_pos).differentiableAt
  have hDDJ : Differentiable ℝ (deriv J) := fun u =>
    (seamLogDensity_hasSecondDeriv P 1 u one_pos).differentiableAt
  have hScale₁ : deriv K = fun u => c*deriv J u := by
    rw [hScale]
    exact scale_deriv J hDJ c
  have hScale₂ : deriv (deriv K) = fun u => c*deriv (deriv J) u := by
    rw [hScale₁]
    exact scale_deriv (deriv J) hDDJ c
  refine ⟨u,hu,?_,?_,?_⟩
  · change deriv K u = 0 at hzero
    rw [hScale₁] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left hc.ne'
  · change 0 < deriv (deriv K) u at hpos
    rw [hScale₂] at hpos
    exact pos_of_mul_pos_right hpos hc.le
  · intro w hw hn
    have ht : K u < K w := hmin w hw hn
    rw [hScale] at ht
    exact lt_of_mul_lt_mul_left ht hc.le

#print axioms actual_singleStation_open_from_weak_seed
end SAQG.Full.Dynamics
