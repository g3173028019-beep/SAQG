import Dynamics.PressureShareSpring
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The positive spring graph also has dense form domain. No finite
first spectral moment of the incident column is used. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open MeasureTheory Set
open scoped RealInnerProductSpace
set_option maxHeartbeats 1050000

theorem inverse_pressure_multiplier_dense_range (P : PositiveShearMeasure) :
    DenseRange (springInverseMultiplier P) := by
  let B := springInverseMultiplier P
  let K := LinearMap.range B.toLinearMap
  have hK : Kᗮ=(⊥ : Submodule ℝ (SpringLp P)) := by
    refine le_antisymm ?_ bot_le
    intro g hg
    have H : inner ℝ (B g) g=0 :=
      (K.mem_orthogonal g).mp hg (B g) ⟨g,rfl⟩
    let f := fun s : ℝ => (Real.sqrt s)⁻¹*(g s)^2
    have hF : (fun s : ℝ => inner ℝ ((B g) s) (g s))=ᵐ[P.mu] f := by
      filter_upwards [spring_inverse_multiplier_ae P g] with s hs
      simp only [B,RCLike.inner_apply',conj_trivial,hs,f]
      ring
    have hI : Integrable f P.mu := (L2.integrable_inner (𝕜:=ℝ) (B g) g).congr hF
    have hn : 0≤ᵐ[P.mu] f := Filter.Eventually.of_forall (fun s => by unfold f; positivity)
    have hzero : (∫ s,f s ∂P.mu)=0 := by
      rw [L2.inner_def,integral_congr_ae hF] at H
      exact H
    have Hz := (integral_eq_zero_iff_of_nonneg_ae hn hI).mp hzero
    rw [Submodule.mem_bot]
    apply Lp.ext
    filter_upwards [Hz,P.gap,Lp.coeFn_zero (μ:=P.mu) (p:=2) (E:=ℝ)] with s hs hgap hz
    rw [hz]
    have hRoot : 0<Real.sqrt s := Real.sqrt_pos.2 (P.gap_pos.trans_le hgap)
    have hsq : (g s)^2=0 := (mul_eq_zero.mp hs).resolve_left (inv_ne_zero hRoot.ne')
    exact sq_eq_zero_iff.mp hsq
  have hTop := (K.topologicalClosure_eq_top_iff).mpr hK
  change Dense (K : Set (SpringLp P))
  rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,hTop] <;> rfl

theorem actual_mounted_spring_dense_at_held_strain
    (P : PositiveShearMeasure) (u : SpringLp P) (h : ℝ) :
    Dense {Y : SpringLp P | ∃ W, ((h,Y),W)∈mountedSpringGraph P u} := by
  have hD := inverse_pressure_multiplier_dense_range P
  have E : ∀ W : SpringLp P,((h,springInverseMultiplier P W+h • u),W)∈mountedSpringGraph P u := by
    intro W
    unfold mountedSpringGraph
    filter_upwards [spring_inverse_multiplier_ae P W,Lp.coeFn_smul h u,
      Lp.coeFn_add (springInverseMultiplier P W) (h • u),P.gap] with s hw hu ha hs
    change W s=Real.sqrt s*((springInverseMultiplier P W+h • u) s-h*u s)
    have hn := (Real.sqrt_pos.2 (P.gap_pos.trans_le hs)).ne'
    rw [ha,Pi.add_apply,hw,hu,Pi.smul_apply,smul_eq_mul,add_sub_cancel_right,
      ← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have hMap : DenseRange (fun W => springInverseMultiplier P W+h • u) := by
    exact (Homeomorph.addRight (h • u)).surjective.denseRange.comp hD
      (Homeomorph.addRight (h • u)).continuous
  apply Dense.mono _ hMap
  rintro _ ⟨W,rfl⟩
  exact ⟨W,E W⟩

#print axioms inverse_pressure_multiplier_dense_range
#print axioms actual_mounted_spring_dense_at_held_strain
end SAQG.Full.Dynamics.PressureShare
