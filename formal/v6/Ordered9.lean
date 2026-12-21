import Experiment9
open Matrix Filter Set
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 2800
set_option autoImplicit false
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

open S09 (Launch)
attribute [local irreducible] movingLaboratory movingU movingInv
variable {p : ChartParameters}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

abbrev Gradient := ℝ × ℝ
def sequenceFilter := (atTop : Filter Gradient).curry (𝓝[≠] (0:ℝ))

theorem iterated {J K Y : Type*} [TopologicalSpace Y]
    {l : Filter J} {m : Filter K} {f : J → K → Y} {g : J → Y} {y : Y}
    (h : ∀ᶠ x in l, Tendsto (f x) m (𝓝 (g x))) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun z : J × K => f z.1 z.2) (l.curry m) (𝓝 y) := by
  intro s hs
  obtain ⟨u,us,op,hy⟩ := mem_nhds_iff.mp hs
  apply mem_curry_iff.mpr
  filter_upwards [h,hg.eventually (op.mem_nhds hy)] with j hj hu
  exact hj (mem_of_superset (op.mem_nhds hu) us)

private theorem inv_grad :
    Tendsto (fun g : Gradient => (g.1⁻¹,g.2⁻¹)) atTop (𝓝 (0:Gradient)) := by
  have x : Tendsto (fun g : Gradient => g.1) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (a,a)).mono fun _ h => h.1
  have z : Tendsto (fun g : Gradient => g.2) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop (a,a)).mono fun _ h => h.2
  exact (tendsto_inv_atTop_zero.comp x).prodMk_nhds (tendsto_inv_atTop_zero.comp z)

def limitMatrix (p : ChartParameters) (n : ℕ) (y ζ c₁ c₂ : ℝ) : Mat4 :=
  expected (r p) (Quiet9.l p) (ζ / sourceLeadingHarmonicMinor n c₁ c₂ y)

def Template (n : ℕ) (y c₁ c₂ η : ℝ) (X Z : M3r) (g : Gradient) : M3r :=
  actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic n c₁ c₂ η y) X Z g.1⁻¹ g.2⁻¹

theorem template_det (n : ℕ) (y c₁ c₂ η : ℝ) (X Z : M3r)
    (hn : (n:ℝ) ≠ 0) (hD : sourceLeadingHarmonicMinor n c₁ c₂ y ≠ 0) :
    ∀ᶠ g in atTop, (Template n y c₁ c₂ η X Z g).det ≠ 0 := by
  let L := sourceLeadingMixedHarmonic n c₁ c₂ η y
  let A (g : Gradient) := actualHarmonicGradientTemplate L X Z g.1 g.2
  have hi : (A 0).det ≠ 0 := by
    change (actualHarmonicGradientTemplate L X Z 0 0).det ≠ 0
    rw [actualHarmonicGradientTemplate_zero]
    exact (original_source_leading_minor_exact n c₁ c₂ η y hn).symm ▸ neg_ne_zero.mpr hD
  have ha : Continuous A := by
    unfold A actualHarmonicGradientTemplate
    fun_prop
  exact inv_grad.eventually (ha.matrix_det.continuousAt.eventually_ne hi)

variable {n : ℕ} {y ζ : ℝ}
theorem array_limit
    (h : SourceRange (rankRef p y)) (hη : 0 < p.η)
    (c₁ c₂ η : ℝ) (X Z : M3r)
    (hn : (n:ℝ) ≠ 0) (hD : sourceLeadingHarmonicMinor n c₁ c₂ y ≠ 0)
    (a : Gradient → Experiment p n y ζ H)
    (input : ∀ᶠ g in atTop, (a g).OnCut ∧
        (a g).b.mixedJet (a g).E = Template n y c₁ c₂ η X Z g * actualSourceGradientMatrix g.1 g.2) :
    Tendsto (fun w : Gradient × ℝ => (a w.1).computed w.2)
      sequenceFilter (𝓝 (limitMatrix p n y ζ c₁ c₂)) := by
  let L := sourceLeadingMixedHarmonic n c₁ c₂ η y
  let rhs₀ := sourceLeadingTimeForcing n ζ y
  let t (g : Gradient) := finiteGradientTimeSolve L X Z rhs₀ (g.1⁻¹,g.2⁻¹)
  have tlim : Tendsto t atTop (𝓝 (![0,0,ζ/sourceLeadingHarmonicMinor n c₁ c₂ y] : Time)) :=
    (original_source_finite_gradient_time_limit n c₁ c₂ η ζ y X Z hn hD).comp inv_grad
  have outer := recover_limit (quiet_nonsingular p y h)
    (tendsto_const_nhds (α:=Gradient) (f:=atTop)) tlim
  rw [quiet_recovery p y _ h hη] at outer
  refine iterated (f:=fun g e => (a g).computed e)
    (g:=fun g => recover (quiet p y) (t g)) ?_ outer
  filter_upwards [input,template_det n y c₁ c₂ η X Z hn hD,
    eventually_ge_atTop ((1,1):Gradient)] with g ha ht hg
  exact (a g).fixed h ha.1 g.1 g.2 c₁ c₂ η X Z
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hg.1)) (ne_of_gt (lt_of_lt_of_le zero_lt_one hg.2)) ht ha.2

theorem persistence {C : Gradient × ℝ → Mat4} (h : SourceRange (rankRef p y))
    (hη : 0 < p.η) (c₁ c₂ : ℝ) (hnz : ζ ≠ 0)
    (hD : sourceLeadingHarmonicMinor n c₁ c₂ y ≠ 0)
    (lim : Tendsto C sequenceFilter (𝓝 (limitMatrix p n y ζ c₁ c₂))) :
    Tendsto (fun z => (C z).det) sequenceFilter
        (𝓝 ((r p)^2 * ζ^2 / (sourceLeadingHarmonicMinor n c₁ c₂ y)^2)) ∧
    ∀ᶠ g in (atTop : Filter Gradient), ∀ᶠ e in 𝓝[≠] (0:ℝ), 0 < (C (g,e)).det := by
  have D : Continuous (fun A : Mat4 => A.det) := continuous_id.matrix_det
  have t := (D.tendsto _).comp lim
  change Tendsto (fun z => (C z).det) sequenceFilter (𝓝 (limitMatrix p n y ζ c₁ c₂).det) at t
  rw [limitMatrix,det_expected,div_pow,←mul_div_assoc] at t
  refine ⟨t,?_⟩
  have hr := r_pos p h.apos h.bpos hη h.mix
  have pos : ∀ᶠ w in sequenceFilter, 0 < (C w).det := t.eventually_const_lt (by positivity)
  exact pos

#print axioms array_limit
#print axioms persistence
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
