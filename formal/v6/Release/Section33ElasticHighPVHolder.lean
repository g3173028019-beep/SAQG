import Release.HighEnergyPV
import Release.Section32PhysicalPVCoreHolder

/-! The original principal-value growth estimate also follows from an
integrable half-Hölder local subtraction and a quartic absolute tail.
This provides a direct version of the manuscript's small middle
interval estimate without assuming existence of a density derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 930000
open Set Filter MeasureTheory Complex
open scoped Topology
namespace SAQG.Release.Section33
open SAQG.Release.PrincipalValue SAQG.Release.HighEnergyPV SAQG.Release.Section32

private def nearMajorant (s y : ℝ) : ℝ :=
  (window s 1).indicator (fun y=> (Real.sqrt |y-s|)⁻¹) y

private theorem window_Ioo_exact (s r : ℝ) : window s r=Ioo (s-r) (s+r) := by
  ext y
  change |y-s|<r ↔ _
  rw [abs_lt]
  exact ⟨fun h=>⟨by linarith [h.1],by linarith [h.2]⟩, fun h=>⟨by linarith [h.1],by linarith [h.2]⟩⟩

private def nearMass : ℝ := ∫ u in Ioo (-1:ℝ) 1,(Real.sqrt |u|)⁻¹

private theorem nearMajorant_integrable_and_mass (s : ℝ) :
    Integrable (nearMajorant s) ∧ (∫ y : ℝ,nearMajorant s y)=nearMass := by
  let f := (Ioo (-1:ℝ) 1).indicator (fun u : ℝ=>(Real.sqrt |u|)⁻¹)
  have F : Integrable f := (integrable_indicator_iff measurableSet_Ioo).mpr
    (reciprocal_sqrt_abs_integrable 1 (by norm_num))
  have E : nearMajorant s = fun y=>f (y-s) := by
    funext y
    by_cases h : y∈window s 1
    · rw [nearMajorant,indicator_of_mem h]
      have E : y-s∈Ioo (-1:ℝ) 1 := abs_lt.mp (show |y-s|<1 from h)
      unfold f
      rw [indicator_of_mem E]
    · rw [nearMajorant,indicator_of_notMem h]
      have E : y-s∉Ioo (-1:ℝ) 1 := fun h'=>h (abs_lt.mpr h')
      unfold f
      rw [indicator_of_notMem E]
  rw [E]
  exact ⟨(by simpa only [sub_eq_add_neg] using F.comp_add_right (-s)),(integral_sub_right_eq_self f s).trans (integral_indicator measurableSet_Ioo)⟩

private theorem small_window_holder_bound (w : ℝ→ℝ) (s C : ℝ) (hs : 2≤s) (_hC : 0≤C)
    (h : ∀ y, |y-s|<1 → |w y-w s|≤C*Real.sqrt |y-s|) :
    ∀ y∈window s 1, |remainder w s (s/2) y|≤C*nearMajorant s y := by
  intro y hy
  by_cases hJ : y∈window s (s/2)
  · rw [remainder,constantCore,indicator_of_mem hJ,nearMajorant,indicator_of_mem hy]
    by_cases h0 : y=s
    · simp [h0]
    · have A : 0 < |y-s| := abs_pos.mpr (sub_ne_zero.mpr h0)
      have B : 0<Real.sqrt |y-s| := Real.sqrt_pos.2 A
      rw [abs_div]
      calc
        _ ≤ (C*Real.sqrt |y-s|)/|y-s| := div_le_div_of_nonneg_right (h y hy) A.le
        _ = (C*Real.sqrt |y-s|)/(Real.sqrt |y-s|)^2 :=
          congrArg (fun x=>(C*Real.sqrt |y-s|)/x) (Real.sq_sqrt A.le).symm
        _ = _ := by field_simp [B.ne']
  · exfalso
    exact hJ ((show |y-s|<1 from hy).trans_le (show (1:ℝ)≤s/2 by linarith))

private theorem quartic_holder_interior
    (w : ℝ→ℝ) (s Q C : ℝ) (hs : 2≤s) (hQ : 0≤Q) (hC : 0≤C)
    (hm : Measurable w) (hw : Integrable w)
    (hTail : ∀ y≥s/2, |w y|≤Q/y^4)
    (hLoc : ∀ y, |y-s|<1 → |w y-w s|≤C*Real.sqrt |y-s|) :
    Integrable (remainder w s (s/2)) ∧
      |interiorTerm w s|≤s*C*nearMass+17*Q/s^2 := by
  let J := window s (s/2)
  let J₀ := window s 1
  let N := nearMajorant s
  let bd := fun y : ℝ=>C*N y+J.indicator (fun _=>17*Q/s^4) y
  have s0 : 0<s := by linarith
  have hJm : MeasurableSet J := by unfold J; rw [window_Ioo_exact]; exact measurableSet_Ioo
  have nI : Integrable N := (nearMajorant_integrable_and_mass s).1
  have fJ : volume J<⊤ := by
    unfold J
    rw [window_Ioo_exact]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have bdI : Integrable bd := (nI.const_mul C).add
    ((integrable_indicator_iff hJm).mpr (integrableOn_const fJ.ne))
  have rm : Measurable (remainder w s (s/2)) := by
    unfold remainder constantCore
    exact (hm.sub (measurable_const.indicator hJm)).div (by fun_prop)
  have near (y : ℝ) (hy : y∈J) : |remainder w s (s/2) y|≤bd y := by
    by_cases H : y∈J₀
    · exact (small_window_holder_bound w s C hs hC hLoc y H).trans
        (by unfold bd; rw [indicator_of_mem hy]; exact le_add_of_nonneg_right (by positivity))
    · have U : 1≤|y-s| := le_of_not_gt H
      have yl : s/2≤y := by linarith [(abs_lt.mp (show |y-s|<s/2 from hy)).1]
      have yg : 0<y := by linarith
      have B : |w y|≤16*Q/s^4 := by
        calc
          _ ≤ Q/y^4 := hTail y yl
          _ ≤ Q/(s/2)^4 :=
            div_le_div_of_nonneg_left hQ (by positivity) (pow_le_pow_left₀ (by positivity) yl 4)
          _ = _ := by ring
      unfold bd N nearMajorant
      rw [indicator_of_mem hy,indicator_of_notMem H,mul_zero,zero_add,remainder,constantCore,indicator_of_mem hy,abs_div]
      exact (div_le_self (abs_nonneg _) U).trans ((abs_sub _ _).trans (by
        have H' := hTail s (show s/2≤s by linarith)
        have A := add_le_add B H'
        convert A using 1
        ring))
  have far (y : ℝ) (hy : y∉J) : |remainder w s (s/2) y|≤(s/2)⁻¹*|w y| := by
    rw [remainder,constantCore,indicator_of_notMem hy,sub_zero,abs_div,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (le_of_not_gt hy)) (abs_nonneg _)
  have nn (y : ℝ) : 0≤bd y := by
    unfold bd
    have N0 : 0≤N y := by
      unfold N nearMajorant
      by_cases H : y∈window s 1
      · rw [indicator_of_mem H]; positivity
      · rw [indicator_of_notMem H]
    have J0 : 0≤J.indicator (fun _=>17*Q/s^4) y := by
      by_cases H : y∈J
      · rw [indicator_of_mem H]; positivity
      · rw [indicator_of_notMem H]
    exact add_nonneg (mul_nonneg hC N0) J0
  have I : Integrable (remainder w s (s/2)) := by
    refine (bdI.add (hw.abs.const_mul ((s/2)⁻¹))).mono' rm.aestronglyMeasurable ?_
    exact ae_of_all _ fun y=>by
      change ‖remainder w s (s/2) y‖≤bd y+(s/2)⁻¹*|w y|
      rw [Real.norm_eq_abs]
      by_cases hy : y∈J
      · exact (near y hy).trans (le_add_of_nonneg_right (by positivity))
      · exact (far y hy).trans (le_add_of_nonneg_left (nn y))
  refine ⟨I,?_⟩
  unfold interiorTerm
  rw [←Real.norm_eq_abs]
  have bound : ‖∫ y in J,s*remainder w s (s/2) y‖ ≤ ∫ y in J,s*bd y := by
    apply norm_integral_le_of_norm_le (bdI.const_mul s).integrableOn
    filter_upwards [ae_restrict_mem (μ := volume) hJm] with y hy
    rw [norm_mul,Real.norm_eq_abs s,abs_of_pos s0,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (near y hy) s0.le
  have ER : (∫ y : ℝ,bd y)=C*nearMass+s*(17*Q/s^4) := by
    change (∫ y : ℝ,C*N y+J.indicator (fun _=>17*Q/s^4) y)=_
    rw [integral_add (nI.const_mul C) ((integrable_indicator_iff hJm).mpr (integrableOn_const fJ.ne)),
      integral_const_mul,(nearMajorant_integrable_and_mass s).2,
      integral_indicator hJm,integral_const,Measure.real_def,Measure.restrict_apply_univ]
    unfold J
    rw [window_Ioo_exact,Real.volume_Ioo,show s+s/2-(s-s/2)=s by ring,ENNReal.toReal_ofReal s0.le,smul_eq_mul]
  change ‖∫ y in J,s*remainder w s (s/2) y‖≤_
  refine bound.trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral bdI (ae_of_all _ nn)) s0.le).trans_eq ?_
  rw [ER]
  field_simp [s0.ne']

theorem high_energy_pv_of_quartic_half_holder (w A : ℝ→ℝ) (Q : ℝ) (hQ : 0≤Q)
    (hw : Integrable w) (hm : Measurable w)
    (hTail : ∀ᶠ y : ℝ in atTop, |w y|≤Q/y^4)
    (hloc : ∀ᶠ s : ℝ in atTop, 0≤A s ∧ ∀ y, |y-s|<1 → |w y-w s|≤A s*Real.sqrt |y-s|)
    (hsmall : Tendsto (fun s : ℝ=>s*A s) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ=>s*principalValue w s (s/2)) atTop (𝓝 (-(∫ y : ℝ,w y))) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hTail
  have E : ∀ᶠ s : ℝ in atTop, Integrable (remainder w s (s/2)) ∧
      |interiorTerm w s|≤s*A s*nearMass+17*Q/s^2 := by
    filter_upwards [hloc,eventually_ge_atTop (max 2 (2*T))] with s h hs
    exact quartic_holder_interior w s Q (A s) ((le_max_left _ _).trans hs) hQ h.1 hm hw
      (fun y hy=>hT y (by linarith [(le_max_right (2:ℝ) (2*T)).trans hs])) h.2
  have V : Tendsto (fun s : ℝ=>17*Q/s^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  have hNear : Tendsto (interiorTerm w) atTop (𝓝 0) := by
    have hb : ∀ᶠ s in atTop, ‖interiorTerm w s‖≤s*A s*nearMass+17*Q/s^2 :=
      E.mono fun s hs=>by simpa only [Real.norm_eq_abs] using hs.2
    refine squeeze_zero_norm' hb ?_
    simpa only [zero_mul,add_zero] using (hsmall.mul_const nearMass).add V
  have Pair := hNear.add (exterior_tends_to_mass w hw hm)
  rw [zero_add] at Pair
  refine Pair.congr' ?_
  filter_upwards [E] with s H
  have hJ : MeasurableSet (window s (s/2)) := by rw [window_Ioo_exact]; exact measurableSet_Ioo
  unfold principalValue interiorTerm
  rw [←integral_const_mul,←integral_add_compl hJ (H.1.const_mul s),←integral_indicator hJ.compl]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    by_cases hy : y∈(window s (s/2))ᶜ
    · rw [exteriorKernel,indicator_of_mem hy,indicator_of_mem hy,remainder,constantCore,
        indicator_of_notMem hy,sub_zero]
      ring
    · rw [exteriorKernel,indicator_of_notMem hy,indicator_of_notMem hy]

theorem eventually_integrable_pv_of_quartic_half_holder (w A : ℝ→ℝ) (Q : ℝ) (hQ : 0≤Q)
    (hw : Integrable w) (hm : Measurable w)
    (hTail : ∀ᶠ y : ℝ in atTop, |w y|≤Q/y^4)
    (hloc : ∀ᶠ s : ℝ in atTop, 0≤A s ∧ ∀ y, |y-s|<1 → |w y-w s|≤A s*Real.sqrt |y-s|) :
    ∀ᶠ s : ℝ in atTop, Integrable (remainder w s (s/2)) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hTail
  filter_upwards [hloc,eventually_ge_atTop (max 2 (2*T))] with s h hs
  exact (quartic_holder_interior w s Q (A s) ((le_max_left _ _).trans hs) hQ h.1 hm hw
      (fun y hy=>hT y (by linarith [(le_max_right (2:ℝ) (2*T)).trans hs])) h.2).1

#print axioms high_energy_pv_of_quartic_half_holder
#print axioms eventually_integrable_pv_of_quartic_half_holder
end SAQG.Release.Section33
