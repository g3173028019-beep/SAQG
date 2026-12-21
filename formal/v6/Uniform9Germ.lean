import Second9
/-! Joint limits for the first divided difference on the punctured ring. -/
open Matrix Filter Set Asymptotics
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
set_option autoImplicit false
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

open S09 (Launch Preparation)
attribute [local irreducible] movingLaboratory movingU movingInv
variable {p : ChartParameters}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]


abbrev punct (y : ℝ) := (𝓝[≠] (0:ℝ)) ×ˢ 𝓝 y
abbrev spine (y : ℝ) := ((0:ℝ),y)

theorem punct_base (y : ℝ) : punct y ≤ 𝓝 (spine y) := by
  rw [spine,nhds_prod_eq]
  exact prod_mono nhdsWithin_le_nhds le_rfl

theorem slice_punct (y : ℝ) :
    Tendsto (fun e : ℝ => (e,y)) (𝓝[≠] (0:ℝ)) (punct y) :=
  tendsto_id.prodMk tendsto_const_nhds

theorem joint_divided (f : ℝ × ℝ → ℝ) (d : ℝ → ℝ)
    (s : ∀ y, ContDiffAt ℝ 1 f (spine y))
    (h : ∀ y, Tendsto (fun e : ℝ => e⁻¹ * f (e,y)) (𝓝[≠] (0:ℝ)) (𝓝 (d y))) (y : ℝ) :
    Tendsto (fun w : ℝ × ℝ => w.1⁻¹ * f w) (punct y) (𝓝 (d y)) := by
  have f0 (z : ℝ) : f (spine z) = 0 := by
    have u : Tendsto (fun e : ℝ => f (e,z)) (𝓝[≠] (0:ℝ)) (𝓝 (f (spine z))) :=
      (s z).continuousAt.tendsto.comp ((slice_punct z).mono_right (punct_base z))
    have v := (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).mul (h z)
    rw [zero_mul] at v
    apply tendsto_nhds_unique u
    apply v.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact mul_inv_cancel_left₀ (show e ≠ 0 from he) _
  let D := fderiv ℝ f (spine y)
  let g (w : ℝ × ℝ) := (w,spine w.2)
  have g0 : Tendsto g (punct y) (𝓝 (spine y,spine y)) :=
    (tendsto_id.mono_right (punct_base y)).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  have E := ((s y).hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.comp_tendsto g0
  have V : (fun w : ℝ × ℝ => f w - w.1 * D (1,0)) =o[punct y] (fun w => w.1) := by
    have b : (fun w => (g w).1 - (g w).2) =O[punct y] (fun w => w.1) := by
      apply isBigO_of_le
      intro w
      simp [g,spine,Prod.norm_def]
    apply (E.trans_isBigO b).congr _ (fun _ => rfl)
    intro w
    change f w - f (spine w.2) - D (w-spine w.2) = _
    rw [f0,sub_zero,show w-spine w.2 = w.1 • ((1,0):ℝ × ℝ) by
      ext <;> simp [spine],map_smul,smul_eq_mul]
  have W : Tendsto (fun w : ℝ × ℝ => w.1⁻¹ * f w) (punct y) (𝓝 (D (1,0))) := by
    have A := V.tendsto_div_nhds_zero.add (tendsto_const_nhds (x := D (1,0)))
    rw [zero_add] at A
    apply A.congr'
    filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ))] with w hw
    have ne : w.1 ≠ 0 := hw
    field_simp
    ring
  have idt : D (1,0) = d y := tendsto_nhds_unique (W.comp (slice_punct y)) (h y)
  rwa [← idt]

theorem uniform_of_local {I : Type*} {l : Filter I} {K : Set ℝ} (hK : IsCompact K)
    {P : I → ℝ → Prop} (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ i in l, ∀ y ∈ K, P i y := by
  have he : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  exact he.curry.mono (fun _ u => u.self_of_nhdsSet)

#print axioms joint_divided

end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9

