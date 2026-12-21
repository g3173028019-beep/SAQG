import Release.RecordMassGraphSubmodule
import Release.RecordMassDomain
import Release.ShiftedMassSelfAdjoint

/-! The actual unbounded real nonnegative mass multiplication operator in
each continuum channel, on its maximal a.e. domain. A bounded real-resolvent
argument proves self-adjointness. -/
namespace SAQG.Release.RecordMassGraph
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal LinearPMap
noncomputable section
set_option maxHeartbeats 950000
variable {α : Type*} [MeasurableSpace α]

def massOperator (μ : Measure α) (c : α→ℝ) : H μ →ₗ.[ℂ] H μ :=
  (multiplicationSubmodule μ (fun t => (c t : ℂ))).toLinearPMap

private theorem zero_output (μ : Measure α) (c : α→ℝ)
    (x : H μ × H μ) (hx : x∈multiplicationSubmodule μ (fun t => (c t : ℂ)))
    (hx₀ : x.1=0) : x.2=0 := by
  apply Lp.ext
  change ∀ᵐ t ∂μ, x.2 t=(c t:ℂ)*x.1 t at hx
  filter_upwards [hx, Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=μ)] with t h h₀
  rw [h,hx₀,h₀,Pi.zero_apply,mul_zero]

theorem massOperator_graph (μ : Measure α) (c : α→ℝ) :
    (massOperator μ c).graph=multiplicationSubmodule μ (fun t => (c t : ℂ)) :=
  Submodule.toLinearPMap_graph_eq _ (zero_output μ c)

theorem massOperator_value_ae (μ : Measure α) (c : α→ℝ) (x : (massOperator μ c).domain) :
    ∀ᵐ t ∂μ, (massOperator μ c x) t=(c t : ℂ)*(x : H μ) t := by
  exact Submodule.mem_graph_toLinearPMap (zero_output μ c) x

theorem massOperator_formal_self (μ : Measure α) (c : α→ℝ) :
    (massOperator μ c).IsFormalAdjoint (massOperator μ c) := by
  intro x y
  simp only [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [massOperator_value_ae μ c x,massOperator_value_ae μ c y] with t hx hy
  rw [hx,hy]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem massOperator_dense (μ : Measure α) (c : α→ℝ) (hc : Measurable c) :
    Dense ((massOperator μ c).domain : Set (H μ)) := by
  convert multiplication_domain_dense μ (fun t => (c t : ℂ))
    (Complex.continuous_ofReal.measurable.comp hc) using 1
  ext x
  change x ∈ (multiplicationSubmodule μ (fun t => (c t : ℂ))).map _ ↔ _
  simp only [Submodule.mem_map, LinearMap.fst_apply, Prod.exists, exists_and_right, exists_eq_right]
  rfl

private theorem nonnegative_resolvent_coeffs {c : ℝ} (hc : 0≤c) :
    0≤(1+c)⁻¹ ∧ (1+c)⁻¹≤1 ∧ 0≤c/(1+c) ∧ c/(1+c)≤1 := by
  have h : 0<1+c := by linarith
  refine ⟨inv_nonneg.mpr h.le,(inv_le_one₀ h).2 (by linarith), div_nonneg hc h.le,?_⟩
  exact (div_le_iff₀ h).2 (by linarith)

theorem massOperator_shift_onto (μ : Measure α) (c : α→ℝ) (hc : Measurable c)
    (hpos : ∀ᵐ t ∂μ, 0≤c t) :
    ∀ w : H μ, ∃ x : (massOperator μ c).domain, massOperator μ c x+(x:H μ)=w := by
  intro w
  let d (t : α) : ℝ := (1+c t)⁻¹
  let e (t : α) : ℝ := c t/(1+c t)
  have hdp : MemLp (fun t => (d t : ℂ)*w t) 2 μ := by
    apply (Lp.memLp w).norm.mono'
      ((show Measurable (fun t => (d t : ℂ)) from by unfold d; fun_prop).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable w))
    filter_upwards [hpos] with t ht
    change ‖(d t : ℂ)*w t‖ ≤ ‖w t‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (nonnegative_resolvent_coeffs ht).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (nonnegative_resolvent_coeffs ht).2.1
  have hep : MemLp (fun t => (e t : ℂ)*w t) 2 μ := by
    apply (Lp.memLp w).norm.mono'
      ((show Measurable (fun t => (e t : ℂ)) from by unfold e; fun_prop).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable w))
    filter_upwards [hpos] with t ht
    change ‖(e t : ℂ)*w t‖ ≤ ‖w t‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (nonnegative_resolvent_coeffs ht).2.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (nonnegative_resolvent_coeffs ht).2.2.2
  let x := hdp.toLp _
  let y := hep.toLp _
  have hdx : ∀ᵐ t ∂μ, x t=(d t : ℂ)*w t := hdp.coeFn_toLp
  have hey : ∀ᵐ t ∂μ, y t=(e t : ℂ)*w t := hep.coeFn_toLp
  have hG : (x,y)∈(massOperator μ c).graph := by
    rw [massOperator_graph]
    change ∀ᵐ t ∂μ, y t=(c t : ℂ)*x t
    filter_upwards [hdx,hey] with t hX hY
    rw [hX,hY]
    simp only [e,d,Complex.ofReal_div,Complex.ofReal_inv, Complex.ofReal_add,Complex.ofReal_one]
    rw [div_eq_mul_inv,mul_assoc]
  obtain ⟨x',hx',hy'⟩ := (LinearPMap.mem_graph_iff (massOperator μ c)).mp hG
  refine ⟨x',?_⟩
  rw [hx',hy']
  apply Lp.ext
  filter_upwards [Lp.coeFn_add y x,hdx,hey,hpos] with t hAdd hX hY ht
  rw [hAdd,Pi.add_apply,hX,hY,←add_mul]
  have hz : e t+d t=1 := by
    have hh : (1+c t)≠0 := by linarith
    dsimp [e,d]
    field_simp [hh]
    ring
  rw [←Complex.ofReal_add,hz,Complex.ofReal_one,one_mul]

theorem massOperator_selfAdjoint (μ : Measure α) (c : α→ℝ) (hc : Measurable c)
    (hpos : ∀ᵐ t ∂μ, 0≤c t) : IsSelfAdjoint (massOperator μ c) :=
  SAQG.Release.ShiftedMassSelfAdjoint.selfAdjoint_of_shift_onto _
    (massOperator_dense μ c hc) (massOperator_formal_self μ c) (massOperator_shift_onto μ c hc hpos)

#print axioms massOperator_graph
#print axioms massOperator_selfAdjoint
end
end SAQG.Release.RecordMassGraph
