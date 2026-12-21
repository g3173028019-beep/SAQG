import Causal.Section10PlanarOrientation
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! The actual Cartesian-to-radial derivative map extends by a
contractive linear map on the genuine planar L² derivatives.
The factor |Q| of the radial derivative exactly fits the log-polar
Jacobian in its L² bound, with no arbitrary norm for the angular fibres. -/
open MeasureTheory Filter Set
open scoped ENNReal
open SAQG.Foundation.LogPolar
namespace SAQG.Causal.Section10
set_option autoImplicit false
noncomputable section
abbrev CartesianEndpointJet := (ℝ × ℝ) →L[ℝ] ℂ
abbrev CartesianEndpointJetL2 := Lp CartesianEndpointJet 2 (volume : Measure (ℝ×ℝ))

theorem chart_ae_pullback_endpoint_jet
    {A B : (ℝ × ℝ) → CartesianEndpointJet} (h : A =ᵐ[volume] B) :
    A ∘ chart =ᵐ[cyl] B ∘ chart := by
  have h' := chart_measure_preserving.quasiMeasurePreserving.ae_eq_comp h
  have p : ∀ᵐ x ∂cyl, jacobianDensity x ≠ 0 := Eventually.of_forall fun x =>
    (ENNReal.ofReal_pos.2 (sq_pos_of_pos (Real.exp_pos x.1))).ne'
  exact (withDensity_ae_eq jacobianDensity_measurable.aemeasurable p).1 h'

def actualEndpointJetRadialRep (A : (ℝ × ℝ) → CartesianEndpointJet) (x : ℝ×ℝ) : ℂ :=
  A (chart x) (chart x)

private theorem actual_chart_radial_norm_bound (p : ℝ×ℝ) :
    ‖chart p‖ ≤ Real.exp p.1 := by
  rw [Prod.norm_def,max_le_iff]
  change |Real.exp p.1 * Real.cos p.2|≤Real.exp p.1 ∧
    |Real.exp p.1 * Real.sin p.2|≤Real.exp p.1
  rw [abs_mul,abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact ⟨mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩),
    mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)⟩

private theorem projectedJet_bound_ae (A : CartesianEndpointJetL2) :
    ∀ᵐ p ∂cyl, ‖actualEndpointJetRadialRep A p‖ ≤
      ‖halfDensity (fun q => (‖A q‖:ℂ)) p‖ := by
  filter_upwards with p
  change ‖A (chart p) (chart p)‖≤ _
  rw [halfDensity,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  exact ((A (chart p)).le_opNorm (chart p)).trans
    (mul_le_mul_of_nonneg_left (actual_chart_radial_norm_bound p) (norm_nonneg _))

private theorem projectedJet_memLp (A : CartesianEndpointJetL2) :
    MemLp (actualEndpointJetRadialRep A) 2 cyl := by
  have AM := (Lp.stronglyMeasurable A).measurable
  have N := halfDensity_L2 (Complex.continuous_ofReal.measurable.comp AM.norm)
    (Lp.memLp A).norm.ofReal
  refine N.mono ?_ (projectedJet_bound_ae A)
  have E : Continuous (fun z : CartesianEndpointJet × (ℝ × ℝ) => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (E.measurable.comp ((AM.comp chart_continuous.measurable).prodMk
    chart_continuous.measurable)).aestronglyMeasurable

def actualEndpointRadialJetLinear : CartesianEndpointJetL2 →ₗ[ℝ] CylinderL2 where
  toFun A := (projectedJet_memLp A).toLp _
  map_add' A B := by
    apply Lp.ext
    filter_upwards [(projectedJet_memLp (A+B)).coeFn_toLp,
      (projectedJet_memLp A).coeFn_toLp,(projectedJet_memLp B).coeFn_toLp,
      Lp.coeFn_add ((projectedJet_memLp A).toLp _) ((projectedJet_memLp B).toLp _),
      chart_ae_pullback_endpoint_jet (Lp.coeFn_add A B)] with p U X Y S D
    rw [U,S,Pi.add_apply,X,Y]
    change (A+B) (chart p) (chart p) = A (chart p) (chart p)+B (chart p) (chart p)
    change (A+B) (chart p) = A (chart p)+B (chart p) at D
    rw [D]
    rfl
  map_smul' c A := by
    apply Lp.ext
    filter_upwards [(projectedJet_memLp (c•A)).coeFn_toLp,
      (projectedJet_memLp A).coeFn_toLp,Lp.coeFn_smul c ((projectedJet_memLp A).toLp _),
      chart_ae_pullback_endpoint_jet (Lp.coeFn_smul c A)] with p U X S D
    rw [U]
    change (c•A) (chart p) (chart p) = _
    change (c•A) (chart p) = c • A (chart p) at D
    rw [D,RingHom.id_apply,S,Pi.smul_apply,X]
    rfl

theorem original_actual_radial_jet_norm_contraction (A : CartesianEndpointJetL2) :
    ‖actualEndpointRadialJetLinear A‖ ≤ ‖A‖ := by
  let f := fun q => (‖A q‖:ℂ)
  have F : MemLp f 2 volume := (Lp.memLp A).norm.ofReal
  have Ha : logPolarUnitary (F.toLp f) =ᵐ[cyl] halfDensity f := by
    filter_upwards [logPolar_rep (F.toLp f),chart_pullback_ae F.coeFn_toLp] with p X Z
    change logPolarLinear (F.toLp f) p = _
    rw [X]
    simp only [halfDensity,Z]
  have B : ‖actualEndpointRadialJetLinear A‖ ≤ ‖logPolarUnitary (F.toLp f)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(projectedJet_memLp A).coeFn_toLp,Ha,projectedJet_bound_ae A] with p U S D
    change ‖(projectedJet_memLp A).toLp (actualEndpointJetRadialRep A) p‖ ≤ _
    rw [U,S]
    exact D
  rw [logPolarUnitary.norm_map, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_congr_norm_ae F.aestronglyMeasurable (Lp.aestronglyMeasurable A) (Eventually.of_forall
      fun p => by simp [f])] at B
  exact B

def actualEndpointRadialJet : CartesianEndpointJetL2 →L[ℝ] CylinderL2 :=
  actualEndpointRadialJetLinear.mkContinuous 1
    (fun A => by simpa using original_actual_radial_jet_norm_contraction A)

theorem original_radial_jet_graph_readback (ψ : (ℝ×ℝ)→ℂ)
    (A : MemLp (fderiv ℝ ψ) 2 volume) :
    actualEndpointRadialJet (A.toLp (fderiv ℝ ψ)) =ᵐ[cyl] planarRadialDerivative ψ := by
  let F := A.toLp (fderiv ℝ ψ)
  filter_upwards [(projectedJet_memLp F).coeFn_toLp,
    chart_ae_pullback_endpoint_jet A.coeFn_toLp] with p U S
  change (projectedJet_memLp F).toLp (actualEndpointJetRadialRep F) p = _
  rw [U]
  unfold actualEndpointJetRadialRep planarRadialDerivative
  change F (chart p) = fderiv ℝ ψ (chart p) at S
  rw [S]

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_actual_radial_jet_norm_contraction
#print axioms SAQG.Causal.Section10.original_radial_jet_graph_readback
