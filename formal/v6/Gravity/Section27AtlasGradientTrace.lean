import Gravity.Section27WeakEnergyInverse
import Gravity.Section27AtlasCover
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Finite measurable atlas patch for the actual section-27 contrast energy.
Weights need not be smooth: no derivative of an atlas weight is taken.
A chart overlap enters through its actual differential change of coordinates,
not by choosing one of two potentially inconsistent energy densities. -/
namespace SAQG.Full.Gravity.ProductScreen.AtlasTrace

open Set MeasureTheory Matrix
open scoped Matrix ENNReal
noncomputable section
set_option autoImplicit false

variable {X : Type*} [MeasurableSpace X]
variable {I : Type*} [Fintype I]

def inChart (U : I → Set X) (i : I) : X → ℝ :=
  (U i).indicator fun _ => 1

omit [MeasurableSpace X] [Fintype I] in
theorem inChart_nonneg (U : I → Set X) (i : I) (x : X) :
    0 ≤ inChart U i x := by
  classical
  by_cases h : x ∈ U i <;> simp [inChart,h]

omit [MeasurableSpace X] in
theorem cover_count_pos (U : I → Set X) (hU : ∀ x, ∃ i, x ∈ U i) (x : X) :
    0 < ∑ i, inChart U i x := by
  classical
  obtain ⟨i,hi⟩ := hU x
  exact Finset.sum_pos' (fun j _ => inChart_nonneg U j x)
    ⟨i,Finset.mem_univ _,by simp [inChart,hi]⟩

def coverWeight (U : I → Set X) (i : I) (x : X) : ℝ :=
  inChart U i x/(∑ j, inChart U j x)

theorem coverWeight_measurable (U : I → Set X) (hU : ∀ i, MeasurableSet (U i)) (i : I) :
    Measurable (coverWeight U i) := by
  have H (j : I) : Measurable (inChart U j) := measurable_const.indicator (hU j)
  exact (H i).div (Finset.measurable_sum _ (fun j _ => H j))

omit [MeasurableSpace X] in
theorem coverWeight_sum (U : I → Set X) (hU : ∀ x, ∃ i, x ∈ U i) (x : X) :
    ∑ i, coverWeight U i x=1 := by
  simp only [coverWeight]
  rw [← Finset.sum_div]
  exact div_self (cover_count_pos U hU x).ne'

omit [MeasurableSpace X] in
theorem coverWeight_nonneg (U : I → Set X) (i : I) (x : X) :
    0≤coverWeight U i x :=
  div_nonneg (inChart_nonneg U i x) (Finset.sum_nonneg (fun j _=>inChart_nonneg U j x))

omit [MeasurableSpace X] in
theorem coverWeight_pos_iff (U : I → Set X) (hU : ∀ x, ∃ i, x ∈ U i) (i : I) (x : X) :
    0<coverWeight U i x ↔ x ∈ U i := by
  classical
  constructor
  · intro h
    by_contra hx
    simp [coverWeight,inChart,hx] at h
  · intro hx
    exact div_pos (by simp [inChart,hx]) (cover_count_pos U hU x)

def inverseForm (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a,b;b,c]

theorem chart_quadratic_form (a b c : ℝ) (p : Fin 2 → ℝ) :
    p ⬝ᵥ (inverseForm a b c *ᵥ p)=dirichletQuad a b c (p 0) (p 1) := by
  simp [inverseForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, dirichletQuad]
  ring

/-- The measured gradients are covectors: matching chart form transforms
are sufficient to make the local energy genuinely independent of the chart. -/
theorem overlap_covector_energy
    (a b c a' b' c' : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin 2 → ℝ) (hp : q=L *ᵥ p)
    (hmetric : Lᵀ * inverseForm a' b' c' * L=inverseForm a b c) :
    dirichletQuad a' b' c' (q 0) (q 1)=dirichletQuad a b c (p 0) (p 1) := by
  rw [← chart_quadratic_form, ← chart_quadratic_form, hp, ← hmetric, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

def atlasEnergy (w a b c p q : I → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i x*dirichletQuad (a i x) (b i x) (c i x) (p i x) (q i x)

omit [MeasurableSpace X] in
/-- Glue covector energies on a genuine atlas after the overlap Jacobians
are known. No joint choice of a global tangent basis is necessary. -/
theorem atlas_energy_eq_any_active_chart
    (w a b c p q : I → X → ℝ) (x : X) (j : I)
    (hw : ∀ i, 0≤w i x) (hsum : ∑ i, w i x=1) (hj : 0<w j x)
    (hchange : ∀ i, 0<w i x → 0<w j x → ∃ L : Matrix (Fin 2) (Fin 2) ℝ,
      ![p i x,q i x]=L *ᵥ ![p j x,q j x] ∧
      Lᵀ*inverseForm (a i x) (b i x) (c i x)*L=inverseForm (a j x) (b j x) (c j x)) :
    atlasEnergy w a b c p q x=dirichletQuad (a j x) (b j x) (c j x) (p j x) (q j x) := by
  let Q (i : I) := dirichletQuad (a i x) (b i x) (c i x) (p i x) (q i x)
  change ∑ i, w i x*Q i=Q j
  calc
    ∑ i, w i x*Q i = ∑ i, w i x*Q j := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hij : i=j
      · rw [hij]
      · rcases (hw i).eq_or_lt with h0|hi
        · simp [←h0]
        · obtain ⟨L,hp,hB⟩ := hchange i hi hj
          exact congrArg (w i x * ·) (overlap_covector_energy _ _ _ _ _ _ L _ _ hp hB)
    _ = Q j := by rw [←Finset.sum_mul,hsum,one_mul]

private def patchIndex (I : Type*) [Fintype I] :
    (I × Fin 2) ≃ Fin (Fintype.card I*2) :=
  ((Fintype.equivFin I).prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

def patchGradient (w a b c p q : I → X → ℝ) (x : X) :
    EuclideanSpace ℝ (Fin (Fintype.card I*2)) :=
  WithLp.toLp 2 (fun k =>
    let ij := (patchIndex I).symm k
    Real.sqrt (w ij.1 x)*
      (WeakEnergy.chartEnergyTrace (a ij.1 x) (b ij.1 x) (c ij.1 x) (p ij.1 x) (q ij.1 x)) ij.2)

omit [MeasurableSpace X] in
theorem patch_gradient_norm_sq
    (w a b c p q : I → X → ℝ) (x : X)
    (hw : ∀ i, 0≤w i x)
    (hpos : ∀ i, 0<w i x → 0<a i x ∧ 0<a i x*c i x-(b i x)^2) :
    ‖patchGradient w a b c p q x‖^2=atlasEnergy w a b c p q x := by
  let G (i : I) := WeakEnergy.chartEnergyTrace (a i x) (b i x) (c i x) (p i x) (q i x)
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ k, (Real.sqrt (w ((patchIndex I).symm k).1 x)*G ((patchIndex I).symm k).1
    ((patchIndex I).symm k).2)^2)=_
  rw [← Equiv.sum_comp (patchIndex I)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  unfold atlasEnergy
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_pow,Real.sq_sqrt (hw i)]
  rw [←Finset.mul_sum,←EuclideanSpace.real_norm_sq_eq]
  rcases (hw i).eq_or_lt with h0|hi
  · simp [←h0]
  · obtain ⟨ha,hdet⟩ := hpos i hi
    rw [WeakEnergy.actual_chart_energy_trace_norm_sq _ _ _ _ _ ha hdet]

theorem patch_gradient_measurable
    (w a b c p q : I → X → ℝ)
    (hw : ∀ i, Measurable (w i)) (ha : ∀ i, Measurable (a i))
    (hb : ∀ i, Measurable (b i)) (hc : ∀ i, Measurable (c i))
    (hp : ∀ i, Measurable (p i)) (hq : ∀ i, Measurable (q i)) :
    Measurable (patchGradient w a b c p q) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (Fintype.card I*2)=>ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro k
  let ij := (patchIndex I).symm k
  suffices H : ∀ (i : I) (j : Fin 2), Measurable (fun x =>
      Real.sqrt (w i x)*
      (WeakEnergy.chartEnergyTrace (a i x) (b i x) (c i x) (p i x) (q i x)) j) by
    exact H ij.1 ij.2
  intro i j
  fin_cases j
  · exact (Real.continuous_sqrt.measurable.comp (hw i)).mul
      ((Real.continuous_sqrt.measurable.comp (ha i)).mul
        ((hp i).add (((hb i).div (ha i)).mul (hq i))))
  · exact (Real.continuous_sqrt.measurable.comp (hw i)).mul
      ((Real.continuous_sqrt.measurable.comp
        ((((ha i).mul (hc i)).sub ((hb i).pow_const 2)).div (ha i))).mul (hq i))

theorem patch_gradient_memLp
    (w a b c p q : I → X → ℝ) (μ : Measure X)
    (hM : Measurable (patchGradient w a b c p q))
    (hw : ∀ i x, 0≤w i x)
    (hpos : ∀ i x, 0<w i x → 0<a i x ∧ 0<a i x*c i x-(b i x)^2)
    (hE : Integrable (atlasEnergy w a b c p q) μ) :
    MemLp (patchGradient w a b c p q) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr
  exact hE.congr (ae_of_all _ fun x => (patch_gradient_norm_sq _ _ _ _ _ _ x
    (fun i=>hw i x) (fun i=>hpos i x)).symm)

/-- The finite atlas trace realizes exactly the source Dirichlet energy
in the same $L^2$ gradient space as the completed weak inverse. -/
theorem actual_patch_l2_dirichlet_integral
    (w a b c p q : I → X → ℝ) (μ : Measure X)
    (hM : Measurable (patchGradient w a b c p q))
    (hw : ∀ i x, 0≤w i x)
    (hpos : ∀ i x, 0<w i x → 0<a i x ∧ 0<a i x*c i x-(b i x)^2)
    (hE : Integrable (atlasEnergy w a b c p q) μ) :
    let G : WeakEnergy.GradientL2 μ (Fintype.card I*2) :=
      (patch_gradient_memLp w a b c p q μ hM hw hpos hE).toLp _
    (∫ x, ‖G x‖^2 ∂μ)=(∫ x, atlasEnergy w a b c p q x ∂μ) := by
  dsimp only
  apply integral_congr_ae
  filter_upwards [(patch_gradient_memLp w a b c p q μ hM hw hpos hE).coeFn_toLp] with x hx
  rw [hx]
  exact patch_gradient_norm_sq _ _ _ _ _ _ x (fun i=>hw i x) (fun i=>hpos i x)

#print axioms cover_count_pos
#print axioms coverWeight_measurable
#print axioms coverWeight_sum
#print axioms coverWeight_pos_iff
#print axioms overlap_covector_energy
#print axioms atlas_energy_eq_any_active_chart
#print axioms patch_gradient_norm_sq
#print axioms patch_gradient_measurable
#print axioms patch_gradient_memLp
#print axioms actual_patch_l2_dirichlet_integral

end
end SAQG.Full.Gravity.ProductScreen.AtlasTrace
