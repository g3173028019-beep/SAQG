import Spatial9Quiet
import S09History
/-! §9, the same spatial rows on the initial slice of each actual CK history. -/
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

open SAQG.Quantum.MaterialRankClosure (Reference)
open S09 (Launch)
attribute [local irreducible] movingLaboratory movingU movingInv
variable {p : ChartParameters}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The three spatial coordinates are in manuscript order x,z,y. -/
def labelled (b : Launch p) (y : ℝ) : Prop :=
  b.q = temporalQuietRing 0 y ∧ (∀ i : Fin 3, b.s i = axis i.succ)

theorem spatial_on_cut (b : Launch p) (y : ℝ) (hb : labelled b y) (i j : Fin 3) :
    actualLowerSpatial p (b.jet 0) i j = form p y (axis i.succ) (axis j.succ) := by
  change S09.vel p b.q 0 + S09.form p b.q (b.s i) (b.s j) = _
  rw [map_zero, zero_add, hb.1, hb.2, hb.2]
  rfl

theorem mixed_at_rest (b : Launch p) (y : ℝ) (hb : labelled b y) (i : Fin 3) :
    b.M i 0 = form p y (axis 0) (axis i.succ) := by
  change S09.vel p b.q (b.m i 0) + S09.form p b.q (b.v 0) (b.s i) = _
  rw [b.m0, b.v0, map_zero, zero_add, hb.1, hb.2]
  rfl

theorem quiet_symmetry (b : Launch p) (y : ℝ) (hb : labelled b y) (u v : MovingInput) :
    form p y u v = form p y v u := by
  have hf := b.hF
  change S09.field p b.q at hf
  rw [hb.1] at hf
  exact S09.symmForm p hf u v

theorem time_at_rest (b : Launch p) (y : ℝ) (hb : labelled b y)
    (h : SourceRange (rankRef p y)) :
    (-(Real.sinh p.η)^2) • S09.N p b.q = form p y (axis 0) (axis 0) := by
  change (-(Real.sinh p.η)^2) • actualCircularWidthNormal p b.q = form p y d0 d0
  rw [hb.1, (time_entries p y h.dpos.ne' h.radius h.apos.ne' h.mix).1, pow_two]
  have hp : actualCircularArcPhase p (temporalQuietRing 0 y) = 0 := by
    simp [actualCircularArcPhase,temporalQuietRing,arcSource,ct,cx,cz,f,Z]
  simp [actualCircularWidthNormal,temporalQuietWidth,hp]

/-- A first derivative at zero for the chosen six normals suffices.  A
correction by the actual launch velocity satisfies this condition. -/
def NormalGerm (p : ChartParameters) (y : ℝ) (A : ℝ → Fin 9 → Tangent) : Prop :=
  ∀ j : Fin 6, A 0 (Fin.castAdd 3 j) = rankNormal p y j ∧
    DifferentiableAt ℝ (fun e => A e (Fin.castAdd 3 j)) 0

theorem corrected_germ (b : Launch p) (y : ℝ) (A : ℝ → Fin 9 → Tangent)
    (first : ∀ j : Fin 6, ∀ e, A e (Fin.castAdd 3 j) = b.corrected (rankNormal p y j) e) :
    NormalGerm p y A := by
  intro j
  constructor
  · rw [first]
    simp [S09.Launch.corrected,actualCorrectedMovingNormal]
  · simp_rw [first]
    exact (S09.corrected_deriv p.κ _ _ _).differentiableAt

private theorem pair_limit (κ : ℝ) {X Y : ℝ → Tangent} {y : Tangent}
    (hx : DifferentiableAt ℝ X 0) (hy : DifferentiableAt ℝ Y 0)
    (y0 : Y 0 = y) :
    Tendsto (fun e => -2 * targetPair κ (X e) (Y e)) (𝓝[≠] (0:ℝ))
      (𝓝 (-2 * targetPair κ (X 0) y)) := by
  subst y
  exact (tendsto_const_nhds.mul (S09.pair_deriv κ hx.hasDerivAt hy.hasDerivAt).continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds

#print axioms time_at_rest
#print axioms corrected_germ

/-- No convergence of the spatial C entries or of the second forms is
postulated. The acceleration and mixed jets come from the launch. -/
theorem physical_rows_tend (b : Launch p) (y : ℝ) (hb : labelled b y)
    (h : SourceRange (rankRef p y))
    (n : ℕ) (ζ : ℝ)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) (quietPhysicalSeed (rankRef p y) 2 y)).det ≠ 0)
    (X : ℝ → H → MovingInput) (q : H) (d : Fin 4 → H) (A : ℝ → Fin 9 → Tangent)
    (hA : NormalGerm p y A)
    (c : ∀ᶠ e in 𝓝[≠] (0:ℝ), b.NativeCut (rankRef p y) n ζ y e (X e) q d) :
    Tendsto (fun e => physical p.κ (movingLaboratory p ∘ X e) (movingU p ∘ X e)
      (movingInv p ∘ X e) q d (A e)) (𝓝[≠] (0:ℝ)) (𝓝 (quiet p y)) := by
  have hdri := b.driven (rankRef p y) n ζ y hb.1 hD hj hM hd
  let B (e : ℝ) (i j : Fin 4) := secondForm (movingLaboratory p ∘ X e)
    (movingU p ∘ X e) (movingInv p ∘ X e) (d i) (d j) q
  have ev (i j : Fin 4) :
      ∃ W : ℝ → Tangent, DifferentiableAt ℝ W 0 ∧
      W 0 = form p y (axis i) (axis j) ∧
      ∀ᶠ e in 𝓝[≠] (0:ℝ), B e i j = W e := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        refine ⟨b.drive (rankRef p y) n ζ y, hdri.2.differentiableAt,
          hdri.1.trans (time_at_rest b y hb h),?_⟩
        exact c.mono fun e he => (b.native_forms _ _ _ _ _ _ _ _ he hD).2.1
      | succ j =>
        refine ⟨b.M j, (b.mDeriv j).differentiableAt, mixed_at_rest b y hb j,?_⟩
        exact c.mono fun e he => (b.native_forms _ _ _ _ _ _ _ _ he hD).2.2.1 j
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        refine ⟨b.M i, (b.mDeriv i).differentiableAt,
          (mixed_at_rest b y hb i).trans (quiet_symmetry b y hb _ _),?_⟩
        filter_upwards [c] with e he
        obtain ⟨hf,_,mixed,_⟩ := b.native_forms _ _ _ _ _ _ _ _ he hD
        exact (raised_connection_torsion_free hf.lab hf.compact hf.inverse hf.inverseOn
          (d i.succ) (d 0)).trans (mixed i)
      | succ j =>
        refine ⟨fun _ => actualLowerSpatial p (b.jet 0) i j,differentiableAt_const _,
          spatial_on_cut b y hb i j, ?_⟩
        exact c.mono fun e he => (b.native_forms _ _ _ _ _ _ _ _ he hD).2.2.2 i j
  refine tendsto_pi_nhds.mpr ?_
  intro l
  have coord (i j : Fin 4) :
      Tendsto (fun e => -2 * targetPair p.κ (A e (Fin.castAdd 3 l)) (B e i j))
        (𝓝[≠] (0:ℝ)) (𝓝 (quiet p y l i j)) := by
    obtain ⟨W,hW,h0,he⟩ := ev i j
    have L := pair_limit p.κ (hA l).2 hW h0
    rw [(hA l).1] at L
    apply L.congr'
    filter_upwards [he] with e eq
    rw [eq]
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => coord i j

#print axioms physical_rows_tend

end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
