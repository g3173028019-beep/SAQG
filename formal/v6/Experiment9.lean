import RankStep9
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

structure Experiment (p : ChartParameters) (n : ℕ) (y ζ : ℝ)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  b : Launch p
  E : Fin 3 → Tangent
  X : ℝ → H → MovingInput
  q : H
  d : Fin 4 → H
  A : ℝ → Fin 9 → Tangent

variable {n : ℕ} {y ζ : ℝ}
namespace Experiment
variable (a : Experiment p n y ζ H)

def computed (e : ℝ) : Mat4 :=
  actualMaterialMissingArray p.κ (movingLaboratory p ∘ a.X e) (movingU p ∘ a.X e)
    (movingInv p ∘ a.X e) a.q a.d (a.A e)

def rows (e : ℝ) : Normals :=
  physical p.κ (movingLaboratory p ∘ a.X e) (movingU p ∘ a.X e)
    (movingInv p ∘ a.X e) a.q a.d (a.A e)

def block (e : ℝ) : M9 :=
  actualMaterialNineNormalMatrix p.κ (movingLaboratory p ∘ a.X e) (movingU p ∘ a.X e)
    (movingInv p ∘ a.X e) a.q a.d (a.A e)

/-- All measurements in this structure concern the same cut and velocity
preparation.  In particular there is no rank or limiting assumption on
the nine-row solve. -/
structure OnCut : Prop where
  base : labelled a.b y
  decoded : (offsetDecodedMatrix p a.b.q).det ≠ 0
  jet : AnalyticCKJetAt a.b.jet 0
  mark : AnalyticAt ℝ (movingActualMark p) (a.b.q,a.b.s 2)
  ck : (analyticCKMatrix p (a.b.jet 0) (quietPhysicalSeed (rankRef p y) 2 y)).det ≠ 0
  germ : NormalGerm p y a.A
  width : ∀ i, targetPair p.κ (a.E i) (S09.N p a.b.q) = 0
  reciprocalX : ∀ i, targetPair p.κ (a.E i) (a.b.seed (rankRef p y) y 0) = if i=0 then 1 else 0
  reciprocalZ : ∀ i, targetPair p.κ (a.E i) (a.b.seed (rankRef p y) y 1) = if i=1 then 1 else 0
  stationary : ∀ i j, targetPair p.κ (a.b.V 0) (actualLowerSpatial p (a.b.jet 0) i j)=0
  normal : ∀ k i j, targetPair p.κ (a.E k) (actualLowerSpatial p (a.b.jet 0) i j)=0
  initial : ∀ᶠ e in 𝓝[≠] (0:ℝ),
    a.b.NativeCut (rankRef p y) n ζ y e (a.X e) a.q a.d ∧
    (∀ i, a.A e (Fin.natAdd 6 i) = a.b.corrected (a.E i) e)

theorem spatial (h : SourceRange (rankRef p y)) (c : a.OnCut) :
    Tendsto a.rows (𝓝[≠] (0:ℝ)) (𝓝 (quiet p y)) :=
  physical_rows_tend a.b y c.base h n ζ c.decoded c.jet c.mark c.ck a.X a.q a.d a.A
    c.germ (c.initial.mono fun _ w => w.1)

theorem block_invertible (h : SourceRange (rankRef p y)) (c : a.OnCut)
    (hs : (a.b.mixedJet a.E).det ≠ 0) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), (a.block e).det ≠ 0 := by
  have h6 : ∀ᶠ e in 𝓝[≠] (0:ℝ), (six (a.rows e)).det ≠ 0 :=
    (S09.inv_limit ((six_cont.tendsto _).comp (a.spatial h c)) (quiet_nonsingular p y h)).1
  have h3 : ∀ᶠ e in 𝓝[≠] (0:ℝ), (a.b.mixed a.E e).det ≠ 0 := by
    have u := (S09.inv_limit (S09.scaled_matrix _ _ (a.b.mixed_jet a.E c.width)) hs).1
    filter_upwards [u] with e he
    rw [det_smul] at he
    exact right_ne_zero_of_mul he
  filter_upwards [h6,h3,c.initial] with e h6e h3e init
  obtain ⟨_,_,hm,hs'⟩ := a.b.native_forms _ _ _ _ _ _ _ _ init.1 c.decoded
  refine physical_rank p.κ (movingLaboratory p ∘ a.X e) (movingU p ∘ a.X e)
    (movingInv p ∘ a.X e) a.q a.d (a.A e) h6e ?_ ?_
  · intro i j k
    rw [init.2,hs']
    unfold S09.Launch.corrected
    rw [original_actual_corrected_normal_keeps_spatial_rows _ _ _ _ _ _ (c.stationary j k)]
    exact c.normal i j k
  · have eq : actualSourceProjectedMixedRows p.κ (movingLaboratory p ∘ a.X e)
        (movingU p ∘ a.X e) (movingInv p ∘ a.X e) a.q a.d (a.A e) = a.b.mixed a.E e := by
      ext i j
      simp only [actualSourceProjectedMixedRows,Matrix.of_apply,init.2,hm,S09.Launch.mixed]
    exact (congrArg Matrix.det eq).symm ▸ h3e

/-- The physical four-by-four solution at fixed gradients. -/
theorem fixed (h : SourceRange (rankRef p y)) (c : a.OnCut)
    (α β c₁ c₂ η : ℝ) (X Z : M3r) (hα : α≠0) (hβ : β≠0)
    (hL : (actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic n c₁ c₂ η y)
      X Z α⁻¹ β⁻¹).det ≠ 0)
    (hRate : a.b.mixedJet a.E =
      actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic n c₁ c₂ η y)
        X Z α⁻¹ β⁻¹ * actualSourceGradientMatrix α β) :
    Tendsto a.computed (𝓝[≠] (0:ℝ))
      (𝓝 (recover (quiet p y) (finiteGradientTimeSolve (sourceLeadingMixedHarmonic n c₁ c₂ η y)
        X Z (sourceLeadingTimeForcing n ζ y) (α⁻¹,β⁻¹)))) := by
  have hd : (a.b.mixedJet a.E).det ≠ 0 := by
    rw [hRate,det_mul]
    exact mul_ne_zero hL (Matrix.det_ne_zero_of_left_inverse (time_gradient_inverse_exact α β hα hβ))
  have hx := a.block_invertible h c hd
  refine physical_limit p.κ (fun e => movingLaboratory p ∘ a.X e) (fun e => movingU p ∘ a.X e)
    (fun e => movingInv p ∘ a.X e) a.q a.d a.A hx (quiet_nonsingular p y h) (a.spatial h c) ?_
  refine a.b.native_physical_limit (rankRef p y) n ζ y c.base.1 c.decoded c.jet c.mark c.ck
    a.E c.width c.reciprocalX c.reciprocalZ α β c₁ c₂ η X Z hα hβ hL hRate a.X a.q a.d a.A
    c.stationary c.normal ?_
  filter_upwards [c.initial,hx] with e he hdet
  exact ⟨he.1,hdet,he.2⟩

#print axioms block_invertible
#print axioms fixed
end Experiment
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
