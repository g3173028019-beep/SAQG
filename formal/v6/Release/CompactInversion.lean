import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! Compactification of positive inverse spectral measures. The compact
coordinate is 1/(1+s), with the endpoint 0 accounting for escape to infinity.
No physical continuum asymptotic enters the compactness argument. -/
namespace SAQG.Release.CompactInversion
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

abbrev Node (a : ℝ) := Set.Icc (0 : ℝ) (1+a)⁻¹

def infinityNode {a : ℝ} (ha : 0 ≤ a) : Node a :=
  ⟨0,le_rfl,inv_nonneg.mpr (by linarith)⟩

def kernel {a : ℝ} (z : ℝ) (r : Node a) : ℝ := (1+(z-1)*(r:ℝ))⁻¹

private theorem one_add_gap_pos {a : ℝ} (ha : 0 ≤ a) : 0 < 1+a := by linarith

private theorem node_le_one {a : ℝ} (ha : 0 ≤ a) (r : Node a) : (r:ℝ) ≤ 1 :=
  r.property.2.trans (inv_le_one_of_one_le₀ (by linarith))

theorem kernel_denominator_pos {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : 0 < z)
    (r : Node a) : 0 < 1+(z-1)*(r:ℝ) := by
  have hn := r.property.1
  have ho := node_le_one ha r
  by_cases h : 1 ≤ z
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr h) hn)
  · have hz' : z-1 ≤ 0 := by linarith
    have hmul := mul_le_mul_of_nonpos_left ho hz'
    linarith

theorem kernel_continuous {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : 0 < z) :
    Continuous (kernel (a:=a) z) := by
  change Continuous (fun r : Node a => (1+(z-1)*(r:ℝ))⁻¹)
  exact (continuous_const.add (continuous_const.mul continuous_subtypeVal)).inv₀
    (fun r => (kernel_denominator_pos ha hz r).ne')

theorem kernel_integrable {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : 0 < z)
    (M : FiniteMeasure (Node a)) : Integrable (kernel z) (M : Measure (Node a)) :=
  (kernel_continuous ha hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def compactResponse {a : ℝ} (z : ℝ) (M : FiniteMeasure (Node a)) : ℝ :=
  ∫ r, kernel z r ∂(M : Measure (Node a))

theorem response_continuous {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : 0 < z) :
    Continuous (compactResponse (a:=a) z) :=
  FiniteMeasure.continuous_integral_of_continuous_of_compactSpace (kernel_continuous ha hz)

theorem compactResponse_one {a : ℝ} (M : FiniteMeasure (Node a)) :
    compactResponse 1 M = (M.mass : ℝ) := by
  simp [compactResponse,kernel,FiniteMeasure.measureReal_eq_coe_coeFn,FiniteMeasure.mass]

/-- For a genuine cluster point, all positive Euclidean resolvent integrals
converge along a common refining filter, not one selected separately for z. -/
theorem response_of_cluster {a : ℝ} (ha : 0 ≤ a) {ι : Type*} {L : Filter ι}
    {M : ι → FiniteMeasure (Node a)} {M₀ : FiniteMeasure (Node a)}
    (hcl : MapClusterPt M₀ L M) {D : ℝ → ℝ}
    (hD : ∀ z > 0, Tendsto (fun i => compactResponse z (M i)) L (𝓝 (D z))) :
    ∀ z > 0, compactResponse z M₀ = D z := by
  intro z hz
  have hc := (response_continuous ha hz).continuousAt (x:=M₀)
  have hc' : ClusterPt (compactResponse z M₀) (𝓝 (D z)) :=
    hcl.clusterPt.map hc (hD z hz)
  have : (𝓝 (compactResponse z M₀) ⊓ 𝓝 (D z)).NeBot := hc'
  exact tendsto_nhds_unique (f := id) inf_le_left inf_le_right

/-- Prokhorov/Riesz compactness supplies the common weak cluster point
directly from an eventual one-point bound. No weak convergence hypothesis. -/
theorem compact_limit_of_response {a : ℝ} (ha : 0 ≤ a) {ι : Type*} {L : Filter ι}
    [L.NeBot] (M : ι → FiniteMeasure (Node a)) {D : ℝ → ℝ}
    (hD : ∀ z > 0, Tendsto (fun i => compactResponse z (M i)) L (𝓝 (D z))) :
    ∃ M₀ : FiniteMeasure (Node a), MapClusterPt M₀ L M ∧
      ∀ z > 0, compactResponse z M₀ = D z := by
  let C : ℝ≥0 := ⟨max (D 1+1) 0, le_max_right _ _⟩
  have hC : D 1 < (C:ℝ) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hmass : ∀ᶠ i in L, (M i).mass ≤ C := by
    filter_upwards [(hD 1 zero_lt_one).eventually_lt_const hC] with i hi
    rw [compactResponse_one] at hi
    exact_mod_cast hi.le
  have hc := isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Node a) C
  have hsubset : Filter.map M L ≤ 𝓟 {ν : FiniteMeasure (Node a) | ν.mass ≤ C} :=
    le_principal_iff.mpr (Filter.mem_map.mpr hmass)
  obtain ⟨M₀,_,hcl⟩ := hc.exists_mapClusterPt hsubset
  exact ⟨M₀,hcl,response_of_cluster ha hcl hD⟩

private def uncoordinate {a : ℝ} (r : Node a) : ℝ := (r : ℝ)⁻¹-1

private def unweight {a : ℝ} (r : Node a) : ℝ≥0∞ := ENNReal.ofReal ((r : ℝ)⁻¹)

private theorem measurable_uncoordinate {a : ℝ} : Measurable (uncoordinate (a:=a)) := by
  unfold uncoordinate
  fun_prop

private theorem measurable_unweight {a : ℝ} : Measurable (unweight (a:=a)) := by
  unfold unweight
  fun_prop

private def away {a : ℝ} (ha : 0 ≤ a) (M : FiniteMeasure (Node a)) : Measure (Node a) :=
  (M : Measure (Node a)).restrict ({infinityNode ha}ᶜ)

def instantaneous {a : ℝ} (ha : 0 ≤ a) (M : FiniteMeasure (Node a)) : ℝ :=
  (M : Measure (Node a)).real {infinityNode ha}

/-- Restrict away from the point at infinity, undo the density weighting,
and push back to the real squared-mass axis. Its total mass need not be finite. -/
def releasedMeasure {a : ℝ} (ha : 0 ≤ a) (M : FiniteMeasure (Node a)) : Measure ℝ :=
  Measure.map uncoordinate ((away ha M).withDensity unweight)

private theorem coordinate_pos_ae {a : ℝ} (ha : 0 ≤ a) (M : FiniteMeasure (Node a)) :
    ∀ᵐ r : Node a ∂(away ha M), 0 < (r:ℝ) := by
  filter_upwards [ae_restrict_mem ((measurableSet_singleton (infinityNode ha)).compl)] with r hr
  apply lt_of_le_of_ne r.property.1
  intro hz
  exact hr (Subtype.ext hz.symm)

private theorem uncoordinate_gap {a : ℝ} (ha : 0 ≤ a) (r : Node a)
    (hr : 0 < (r:ℝ)) : a ≤ uncoordinate r := by
  unfold uncoordinate
  have hh : (1+a) ≤ (r:ℝ)⁻¹ := (le_inv_comm₀ (one_add_gap_pos ha) hr).mpr r.property.2
  linarith

theorem releasedMeasure_gap {a : ℝ} (ha : 0 ≤ a) (M : FiniteMeasure (Node a)) :
    ∀ᵐ y ∂(releasedMeasure ha M), a ≤ y := by
  unfold releasedMeasure
  rw [ae_map_iff measurable_uncoordinate.aemeasurable measurableSet_Ici]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (coordinate_pos_ae ha M).mono (fun r hr => uncoordinate_gap ha r hr)

private theorem weighted_kernel {a : ℝ} (ha : 0 ≤ a) {z : ℝ} (hz : 0 < z)
    (r : Node a) (hr : 0 < (r:ℝ)) :
    (unweight r).toReal • (uncoordinate r+z)⁻¹ = kernel z r := by
  rw [unweight,ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),smul_eq_mul]
  unfold uncoordinate kernel
  have h₁ : 0 < (r:ℝ)⁻¹-1+z := by
    have hg := uncoordinate_gap ha r hr
    unfold uncoordinate at hg
    linarith
  have h₂ := kernel_denominator_pos ha hz r
  field_simp [hr.ne',h₁.ne',h₂.ne']
  ring

theorem released_integrable {a : ℝ} (ha : 0 ≤ a) (M : FiniteMeasure (Node a))
    {z : ℝ} (hz : 0 < z) :
    Integrable (fun y : ℝ => (y+z)⁻¹) (releasedMeasure ha M) := by
  have hm : Measurable (fun y : ℝ => (y+z)⁻¹) := by fun_prop
  unfold releasedMeasure
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_uncoordinate.aemeasurable,
    integrable_withDensity_iff_integrable_smul' measurable_unweight (by
      exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hi : Integrable (kernel z) (away ha M) :=
    (kernel_integrable ha hz M).mono_measure Measure.restrict_le_self
  exact hi.congr ((coordinate_pos_ae ha M).mono (fun r hr => (weighted_kernel ha hz r hr).symm))

theorem released_integral {a : ℝ} (ha : 0 ≤ a) (M : FiniteMeasure (Node a))
    {z : ℝ} (hz : 0 < z) :
    compactResponse z M = instantaneous ha M + ∫ y : ℝ, (y+z)⁻¹ ∂(releasedMeasure ha M) := by
  have hm : Measurable (fun y : ℝ => (y+z)⁻¹) := by fun_prop
  unfold releasedMeasure
  rw [integral_map measurable_uncoordinate.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_unweight
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [integral_congr_ae ((coordinate_pos_ae ha M).mono (weighted_kernel ha hz))]
  unfold compactResponse instantaneous away
  rw [← integral_add_compl (measurableSet_singleton (infinityNode ha))
    (kernel_integrable ha hz M),integral_singleton]
  simp [kernel,infinityNode]

/-- A common compact limit reconstructs the actual positive spectral measure.
A possible nonzero boundary mass is retained, not thrown away. -/
theorem continuum_inverse_of_compact_response {a : ℝ} (ha : 0 ≤ a) {ι : Type*}
    {L : Filter ι} [L.NeBot] (M : ι → FiniteMeasure (Node a)) {F : ℝ}
    (D : ℝ → ℝ)
    (hD : ∀ z > 0, Tendsto (fun i => (F*z)⁻¹+compactResponse z (M i)) L (𝓝 (D z))) :
    ∃ M₀ : FiniteMeasure (Node a), MapClusterPt M₀ L M ∧
      0 ≤ instantaneous ha M₀ ∧ (∀ᵐ y ∂(releasedMeasure ha M₀), a ≤ y) ∧
      ∀ z > 0, Integrable (fun y : ℝ => (y+z)⁻¹) (releasedMeasure ha M₀) ∧
        D z = instantaneous ha M₀+(F*z)⁻¹+
          ∫ y : ℝ, (y+z)⁻¹ ∂(releasedMeasure ha M₀) := by
  have ht z (hz : 0 < z) :
      Tendsto (fun i => compactResponse z (M i)) L (𝓝 (D z-(F*z)⁻¹)) := by
    simpa using (hD z hz).sub tendsto_const_nhds (b:=(F*z)⁻¹)
  obtain ⟨M₀,hcl,hM⟩ := compact_limit_of_response ha M ht
  refine ⟨M₀,hcl,ENNReal.toReal_nonneg,releasedMeasure_gap ha M₀,?_⟩
  intro z hz
  refine ⟨released_integrable ha M₀ hz, ?_⟩
  have hMz := hM z hz
  rw [released_integral ha M₀ hz] at hMz
  linarith

#print axioms kernel_denominator_pos
#print axioms kernel_continuous
#print axioms kernel_integrable
#print axioms response_continuous
#print axioms compactResponse_one
#print axioms response_of_cluster
#print axioms compact_limit_of_response
#print axioms releasedMeasure_gap
#print axioms released_integrable
#print axioms released_integral
#print axioms continuum_inverse_of_compact_response

section Pack

variable {a : ℝ} (ha : 0 ≤ a)
private def coordinate (y : ℝ) : Node a :=
  ⟨(1+max a y)⁻¹, inv_nonneg.mpr (by linarith [le_max_left a y]),
    (inv_le_inv₀ (by linarith [le_max_left a y]) (one_add_gap_pos ha)).2
      (by linarith [le_max_left a y])⟩

private theorem coordinate_continuous : Continuous (coordinate ha) := by
  exact ((show Continuous (fun y : ℝ => 1+max a y) by fun_prop).inv₀
    (fun y => (by linarith [le_max_left a y] : 0 < 1+max a y).ne')).subtype_mk _

private def downweight (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((coordinate ha y : ℝ))

private theorem measurable_downweight : Measurable (downweight ha) :=
  ENNReal.measurable_ofReal.comp (continuous_subtypeVal.comp (coordinate_continuous ha)).measurable

private theorem weighted_finite (N : FiniteMeasure ℝ) :
    IsFiniteMeasure ((N : Measure ℝ).withDensity (downweight ha)) := by
  have hle : (N : Measure ℝ).withDensity (downweight ha) ≤ (N : Measure ℝ) := by
    calc
      _ ≤ (N : Measure ℝ).withDensity 1 := by
        apply withDensity_mono
        exact Filter.Eventually.of_forall (fun y => by
          simpa [downweight] using ENNReal.ofReal_le_ofReal (node_le_one ha (coordinate ha y)))
      _ = _ := withDensity_one
  exact ⟨lt_of_le_of_lt (Measure.le_iff'.mp hle univ) (measure_lt_top _ _)⟩

/-- Put the finite response into compact coordinates, retaining its known
instantaneous amount as an atom at the added endpoint. -/
def pack (d : ℝ) (N : FiniteMeasure ℝ) : FiniteMeasure (Node a) := by
  let W := (N : Measure ℝ).withDensity (downweight ha)
  haveI : IsFiniteMeasure W := weighted_finite ha N
  haveI : IsFiniteMeasure (W.map (coordinate ha)) := W.isFiniteMeasure_map _
  haveI : IsFiniteMeasure (ENNReal.ofReal d • Measure.dirac (infinityNode ha)) :=
    ⟨by simp⟩
  exact ⟨ENNReal.ofReal d • Measure.dirac (infinityNode ha) + W.map (coordinate ha), inferInstance⟩

private theorem packed_kernel {z : ℝ} (hz : 0 < z) (y : ℝ) (hy : a ≤ y) :
    (downweight ha y).toReal • kernel z (coordinate ha y) = (y+z)⁻¹ := by
  rw [downweight,ENNReal.toReal_ofReal (coordinate ha y).property.1,smul_eq_mul]
  have h₁ : 0 < 1+y := by linarith
  have h₂ : 0 < y+z := by linarith
  have hp := kernel_denominator_pos ha hz (coordinate ha y)
  change 0 < 1+(z-1)*(1+max a y)⁻¹ at hp
  rw [max_eq_right hy] at hp
  simp only [kernel,coordinate,max_eq_right hy]
  field_simp [h₁.ne',h₂.ne',hp.ne']
  rw [show 1+y+(z-1) = y+z by ring,div_self h₂.ne']

theorem pack_response {d : ℝ} (hd : 0 ≤ d) (N : FiniteMeasure ℝ)
    (hgap : ∀ᵐ y ∂(N : Measure ℝ), a ≤ y) {z : ℝ} (hz : 0 < z) :
    compactResponse z (pack ha d N) = d + ∫ y : ℝ, (y+z)⁻¹ ∂(N : Measure ℝ) := by
  let W := (N : Measure ℝ).withDensity (downweight ha)
  have : IsFiniteMeasure W := weighted_finite ha N
  have : IsFiniteMeasure (W.map (coordinate ha)) := W.isFiniteMeasure_map _
  have hi := kernel_continuous ha hz
  have hk : Integrable (kernel z) (W.map (coordinate ha)) :=
    hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdirac : Integrable (kernel z) (ENNReal.ofReal d • Measure.dirac (infinityNode ha)) :=
    (integrable_dirac (f:=kernel z) (a:=infinityNode ha) (by finiteness)).smul_measure
      ENNReal.ofReal_ne_top
  change (∫ r, kernel z r ∂(ENNReal.ofReal d • Measure.dirac (infinityNode ha) +
      W.map (coordinate ha))) = _
  rw [integral_add_measure hdirac hk, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hd, integral_map (coordinate_continuous ha).measurable.aemeasurable
      hi.aestronglyMeasurable]
  change _ + (∫ y, kernel z (coordinate ha y) ∂((N : Measure ℝ).withDensity (downweight ha))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_downweight ha)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    integral_congr_ae (hgap.mono (fun y hy => packed_kernel ha hz y hy))]
  simp [kernel,infinityNode]

/-- It suffices that measured kernels converge to the actual K on z>0.
The finite response measures can vary arbitrarily; no weak limit is assumed
and a positive compact limit is constructed simultaneously for all z. -/
theorem continuum_inverse_from_measured_K {ι : Type*} {L : Filter ι} [L.NeBot]
    (Kₙ : ι → ℝ → ℝ) (K : ℝ → ℝ) (F : ℝ) (dₙ : ι → ℝ)
    (Nₙ : ι → FiniteMeasure ℝ) (hd : ∀ i, 0 ≤ dₙ i)
    (hgap : ∀ i, ∀ᵐ y ∂(Nₙ i : Measure ℝ), a ≤ y)
    (hN : ∀ i z, 0 < z → (Kₙ i z)⁻¹ =
      dₙ i+(F*z)⁻¹+∫ y : ℝ, (y+z)⁻¹ ∂(Nₙ i : Measure ℝ))
    (hK : ∀ z > 0, Tendsto (fun i => Kₙ i z) L (𝓝 (K z)))
    (hK₀ : ∀ z > 0, K z ≠ 0) :
    ∃ M₀ : FiniteMeasure (Node a), MapClusterPt M₀ L (fun i => pack ha (dₙ i) (Nₙ i)) ∧
      0 ≤ instantaneous ha M₀ ∧ (∀ᵐ y ∂(releasedMeasure ha M₀), a ≤ y) ∧
      ∀ z > 0, Integrable (fun y : ℝ => (y+z)⁻¹) (releasedMeasure ha M₀) ∧
        (K z)⁻¹ = instantaneous ha M₀+(F*z)⁻¹+
          ∫ y : ℝ, (y+z)⁻¹ ∂(releasedMeasure ha M₀) := by
  apply continuum_inverse_of_compact_response ha (fun i => pack ha (dₙ i) (Nₙ i)) (fun z => (K z)⁻¹)
  intro z hz
  apply ((hK z hz).inv₀ (hK₀ z hz)).congr'
  filter_upwards with i
  rw [pack_response ha (hd i) (Nₙ i) (hgap i) hz, hN i z hz]
  ring

end Pack

/-- If physical high-frequency K diverges, no compact limit mass can sit at
infinity. The assertion is exact and does not require a separate weak limit. -/
theorem no_instantaneous_of_K_atTop {a : ℝ} (ha : 0 ≤ a)
    (M : FiniteMeasure (Node a)) (K : ℝ → ℝ) (F : ℝ) (hF : 0 < F)
    (hK : Tendsto K atTop atTop)
    (hEq : ∀ z > 0, (K z)⁻¹ = instantaneous ha M+(F*z)⁻¹+
      ∫ y : ℝ, (y+z)⁻¹ ∂(releasedMeasure ha M)) :
    instantaneous ha M = 0 := by
  have hlim : Tendsto (fun z => (K z)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hK
  have hl : ∀ᶠ z in (atTop : Filter ℝ), instantaneous ha M ≤ (K z)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hi : 0 ≤ ∫ y : ℝ, (y+z)⁻¹ ∂(releasedMeasure ha M) := by
      apply integral_nonneg_of_ae
      filter_upwards [releasedMeasure_gap ha M] with y hy
      exact inv_nonneg.mpr (by linarith)
    rw [hEq z hz]
    linarith [inv_nonneg.mpr (mul_nonneg hF.le hz.le)]
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hl) ENNReal.toReal_nonneg

#print axioms pack_response
#print axioms continuum_inverse_from_measured_K
#print axioms no_instantaneous_of_K_atTop

end
end SAQG.Release.CompactInversion
