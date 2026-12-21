import Uniform9Template
/-! Compactness in the outer gradient limit.  Any open test on angle
and the whole array may be used, including strict positivity of det C. -/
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


variable {ζ : ℝ}

def invPair (g : Gradient) := (g.1⁻¹,g.2⁻¹)

theorem invPair_zero : Tendsto invPair atTop (𝓝 0) := by
  have x : Tendsto (fun g : Gradient => g.1) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (a,a)).mono fun _ h => h.1
  have z : Tendsto (fun g : Gradient => g.2) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (a,a)).mono fun _ h => h.2
  exact (tendsto_inv_atTop_zero.comp x).prodMk_nhds (tendsto_inv_atTop_zero.comp z)

theorem joint_template (f : ℝ → Frame p)
    (h : ∀ᶠ g in (atTop : Filter Gradient), Continuous (ringT f g)) (y : ℝ) :
    Tendsto (fun w : Gradient × ℝ => ringT f w.1 w.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (ringL f y)) := by
  obtain ⟨cl,cx,cz⟩ := three_trials (ringL f) (fun y => (f y).mat y 0) (fun y => (f y).mat y 1) h
  let l := (atTop : Filter Gradient) ×ˢ 𝓝 y
  have g : Tendsto (fun w : Gradient × ℝ => invPair w.1) l (𝓝 0) :=
    invPair_zero.comp tendsto_fst
  have s : Tendsto (@Prod.snd Gradient ℝ) l (𝓝 y) := tendsto_snd
  have A := (((cl.tendsto y).comp s).add (g.fst_nhds.smul ((cx.tendsto y).comp s))).add
    (g.snd_nhds.smul ((cz.tendsto y).comp s))
  simpa only [Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero] using! A

theorem outer_at (f : ℝ → Frame p) (ζ y : ℝ)
    (h : SourceRange (rankRef p y)) (hη : 0 < p.η)
    (hD : sourceLeadingHarmonicMinor 2 (f y).c₁ (f y).c₂ y ≠ 0)
    (hq : Continuous (quiet p))
    (ht : ∀ᶠ g in (atTop : Filter Gradient), Continuous (ringT f g)) :
    (∀ᶠ w in (atTop : Filter Gradient) ×ˢ 𝓝 y, (ringT f w.1 w.2).det ≠ 0) ∧
    Tendsto (fun w : Gradient × ℝ => ringSolve f ζ w.1 w.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (ringLimit f ζ y)) := by
  have ld : (ringL f y).det ≠ 0 := by
    rw [ringL,original_source_leading_minor_exact _ _ _ _ _ (by norm_num)]
    exact neg_ne_zero.mpr hD
  obtain ⟨dt,ti⟩ := matrix_at (joint_template f ht y) ld
  let l := (atTop : Filter Gradient) ×ˢ 𝓝 y
  have g : Tendsto (fun w : Gradient × ℝ => invPair w.1) l (𝓝 0) :=
    invPair_zero.comp tendsto_fst
  have s : Tendsto (@Prod.snd Gradient ℝ) l (𝓝 y) := tendsto_snd
  have R : Continuous (sourceLeadingTimeForcing 2 ζ) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [sourceLeadingTimeForcing] <;> fun_prop
  have mul : Continuous (fun w : M3r × Time => w.1 *ᵥ w.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have scale : Continuous (fun w : Gradient × Time => fromInverseGradientCoefficients w.1 w.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [fromInverseGradientCoefficients] <;> fun_prop
  let a := (ringL f y)⁻¹ *ᵥ sourceLeadingTimeForcing 2 ζ y
  have v := (mul.tendsto ((ringL f y)⁻¹,sourceLeadingTimeForcing 2 ζ y)).comp
    (ti.prodMk_nhds ((R.tendsto y).comp s))
  have t := (scale.tendsto _).comp (g.prodMk_nhds v)
  have V := recover_limit (quiet_nonsingular p y h) ((hq.tendsto y).comp s) t
  have w0 : fromInverseGradientCoefficients 0 a =
      (![0,0,ζ/sourceLeadingHarmonicMinor 2 (f y).c₁ (f y).c₂ y] : Time) := by
    funext i
    fin_cases i
    · simp [fromInverseGradientCoefficients]
    · simp [fromInverseGradientCoefficients]
    · exact original_source_leading_third_time_coefficient 2 (f y).c₁ (f y).c₂ ((f y).aux y) ζ y (by norm_num) hD
  have E : recover (quiet p y) (fromInverseGradientCoefficients 0 a) = ringLimit f ζ y := by
    rw [w0,quiet_recovery p y _ h hη]
    simp only [ringLimit,limitMatrix,Nat.cast_ofNat]
  refine ⟨dt,?_⟩
  rw [← E]
  simpa only [ringSolve,finiteTarget,finiteGradientTimeSolve,invPair,ringT,ringL,Function.comp_def,Nat.cast_ofNat,a] using! V

theorem outer_uniform (f : ℝ → Frame p) (ζ : ℝ) {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ y, SourceRange (rankRef p y)) (hη : 0 < p.η)
    (hD : ∀ y ∈ K, sourceLeadingHarmonicMinor 2 (f y).c₁ (f y).c₂ y ≠ 0)
    (hq : Continuous (quiet p))
    (ht : ∀ᶠ g in (atTop : Filter Gradient), Continuous (ringT f g))
    (U : Set (ℝ × Mat4)) (op : IsOpen U) (inside : ∀ y ∈ K, (y,ringLimit f ζ y) ∈ U) :
    ∀ᶠ g in (atTop : Filter Gradient), ∀ y ∈ K,
      (ringT f g y).det ≠ 0 ∧ (y,ringSolve f ζ g y) ∈ U := by
  apply uniform_of_local hK
  intro y hy
  obtain ⟨d,t⟩ := outer_at f ζ y (h y) hη (hD y hy) hq ht
  exact d.and ((tendsto_snd.prodMk_nhds t).eventually (op.mem_nhds (inside y hy)))

#print axioms outer_uniform

end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9

