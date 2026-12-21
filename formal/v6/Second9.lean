import Ordered9
import S09Joined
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

open S09 (Preparation)
open SAQG.Quantum.MaterialRankClosure (second_harmonic_strict_bound harmonicMinor)

/-- Fixed reciprocal frame and harmonic data on the quiet ring. The
gradients may vary but these fields, and hence the two transverse
correction matrices, do not. -/
structure Frame (p : ChartParameters) where
  E : Fin 3 → Tangent
  P : Tangent →ₗ[ℝ] Time
  pairing : ∀ v i, P v i = targetPair p.κ (E i) v
  E₁ : MovingInput → Tangent
  E₂ : MovingInput → Tangent
  E₃ : MovingInput → Tangent
  c₁ : ℝ
  c₂ : ℝ
  η₁ : ℝ
  η₂ : ℝ

variable (f : Frame p) (y ζ : ℝ)

def Frame.aux : ℝ := Real.cos (2*y)/2*f.η₁ + Real.sin (2*y)*f.η₂

def Frame.mat (i : Fin 3) : M3r :=
  actualHarmonicTransverseCorrection i i y (movingU p) (movingInv p) f.E₁ f.E₂ f.P

/-- Inputs are the physical germs, not a prescribed leading matrix
or the invertibility of any amplitude-dependent matrix. -/
structure Prepared (g : Gradient) (a : Experiment p 2 y ζ H) (c : Preparation p) : Prop where
  launch : a.b = c.data
  axes : ∀ i, c.s i = actualHarmonicRingDirection i
  point : c.q = temporalQuietRing 0 y
  dual : a.E = f.E
  mark : AnalyticAt ℝ (movingActualMark p) (c.q,c.s 2)
  ck : (analyticCKMatrix p (c.data.jet 0) (quietPhysicalSeed (rankRef p y) 2 y)).det ≠ 0
  width : ∀ i, targetPair p.κ (f.E i) (S09.N p c.q) = 0
  germ : c.Y =ᶠ[𝓝 c.q] actualJointHarmonicLaunch 2 g.1 g.2 f.E₁ f.E₂ f.E₃
  e₁ : DifferentiableMaterialTest f.E₁ c.q
  e₂ : DifferentiableMaterialTest f.E₂ c.q
  e₃ : DifferentiableMaterialTest f.E₃ c.q
  anchor₁ : f.E₁ c.q = c.data.seed (rankRef p y) y 0
  anchor₂ : f.E₂ c.q = c.data.seed (rankRef p y) y 1
  f₁ : f.P (f.E₁ c.q) = ![1,0,0]
  f₂ : f.P (f.E₂ c.q) = ![0,1,0]
  f₃ : f.P (f.E₃ c.q) = ![0,0,1]
  g₁ : f.P (covariant (movingU p) (movingInv p) f.E₁ (c.s 2) c.q) = ![0,f.c₁,f.η₁]
  g₂ : f.P (covariant (movingU p) (movingInv p) f.E₂ (c.s 2) c.q) = ![0,f.c₂,f.η₂]
  stationary : ∀ i j, targetPair p.κ (c.data.V 0) (actualLowerSpatial p (c.data.jet 0) i j)=0
  normal : ∀ k i j, targetPair p.κ (f.E k) (actualLowerSpatial p (c.data.jet 0) i j)=0
  first : ∀ j : Fin 6, ∀ e, a.A e (Fin.castAdd 3 j) = c.data.corrected (rankNormal p y j) e
  cut : ∀ᶠ e in 𝓝[≠] (0:ℝ),
    c.data.NativeCut (rankRef p y) 2 ζ y e (a.X e) a.q a.d ∧
    (∀ i, a.A e (Fin.natAdd 6 i) = c.data.corrected (f.E i) e)

omit [CompleteSpace H] in
theorem ready {g : Gradient} {a : Experiment p 2 y ζ H} {c : Preparation p}
    (q : Prepared f y ζ g a c) (hα : g.1 ≠ 0) (hβ : g.2 ≠ 0) :
    a.OnCut ∧ a.b.mixedJet a.E =
      Template 2 y f.c₁ f.c₂ (f.aux y) (f.mat y 0) (f.mat y 1) g *
        actualSourceGradientMatrix g.1 g.2 := by
  have L : labelled c.data y := by
    refine ⟨q.point,?_⟩
    intro i
    change c.s i = _
    rw [q.axes]
    fin_cases i <;> rfl
  have D := c.data.reciprocal_drives (rankRef p y) y f.E f.P f.pairing
    (q.anchor₁ ▸ q.f₁) (q.anchor₂ ▸ q.f₂)
  have G := c.data.second_harmonic_gradient g.1 g.2 f.c₁ f.c₂ f.η₁ f.η₂ y hα hβ
    (S09.lift p c.Y) (S09.lift_analytic p _ _ c.hF c.hD c.analytic).differentiableAt
    rfl (fun _ => rfl) q.point q.axes f.E f.P f.pairing f.E₁ f.E₂ f.E₃
    (q.germ.symm.trans c.dec) q.e₁ q.e₂ q.e₃ q.f₁ q.f₂ q.f₃ q.g₁ q.g₂
  have lab := q.launch
  have dual := q.dual
  rcases a with ⟨b,E,X,x,d,A⟩
  change b = c.data at lab
  change E = f.E at dual
  subst b E
  constructor
  · exact ⟨L,c.hD,c.analytic_data,q.mark,q.ck,corrected_germ c.data y A q.first,
           q.width,D.1,D.2,q.stationary,q.normal,q.cut⟩
  · change c.data.mixedJet f.E = _
    simp only [Template,Nat.cast_ofNat]
    exact G

theorem D_positive (c₁ c₂ y : ℝ) (h₁ : |c₁|≤32/15) (h₂ : |c₂|≤Real.sqrt 3/4) :
    0 < sourceLeadingHarmonicMinor 2 c₁ c₂ y := by
  obtain ⟨hp,lb⟩ := second_harmonic_strict_bound c₁ c₂ y h₁ h₂
  simpa only [sourceLeadingHarmonicMinor, harmonicMinor, show (2:ℝ)^2=4 by norm_num]
    using hp.trans_le lb

theorem actual_ordered_array_and_positive_determinant
    (h : SourceRange (rankRef p y)) (hη : 0 < p.η) (hnz : ζ ≠ 0)
    (h₁ : |f.c₁|≤32/15) (h₂ : |f.c₂|≤Real.sqrt 3/4)
    (a : Gradient → Experiment p 2 y ζ H)
    (phys : ∀ᶠ g in atTop, ∃ c : Preparation p, Prepared f y ζ g (a g) c) :
    Tendsto (fun w : Gradient × ℝ => (a w.1).computed w.2) sequenceFilter
       (𝓝 (limitMatrix p 2 y ζ f.c₁ f.c₂)) ∧
    Tendsto (fun w : Gradient × ℝ => ((a w.1).computed w.2).det) sequenceFilter
       (𝓝 ((r p)^2 * ζ^2 / (sourceLeadingHarmonicMinor 2 f.c₁ f.c₂ y)^2)) ∧
    ∀ᶠ g in (atTop : Filter Gradient), ∀ᶠ e in 𝓝[≠] (0:ℝ), 0 < ((a g).computed e).det := by
  have hd : sourceLeadingHarmonicMinor (2:ℕ) f.c₁ f.c₂ y ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (D_positive f.c₁ f.c₂ y h₁ h₂).ne'
  have limit := array_limit h hη f.c₁ f.c₂ (f.aux y) (f.mat y 0) (f.mat y 1)
    (by norm_num : ((2:ℕ):ℝ)≠0) hd a
  have exactL : Tendsto (fun w : Gradient × ℝ => (a w.1).computed w.2)
       sequenceFilter (𝓝 (limitMatrix p 2 y ζ f.c₁ f.c₂)) := by
    apply limit
    filter_upwards [phys,eventually_ge_atTop ((1,1):Gradient)] with g q hg
    obtain ⟨c,hc⟩ := q
    exact ready f y ζ hc (ne_of_gt (lt_of_lt_of_le zero_lt_one hg.1))
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hg.2))
  refine ⟨exactL,?_⟩
  simpa only [Nat.cast_ofNat] using persistence h hη f.c₁ f.c₂ hnz hd exactL

#print axioms ready
#print axioms actual_ordered_array_and_positive_determinant
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
