import Strict9
import Uniform9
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
open SAQG.Quantum.MaterialRankClosure (nativeLeadingMatrix)


/-- One and the same pair of finite positive gradients, and one
amplitude interval, work for every angle. The source angular
coefficients are calculated, rather than tuned. -/
theorem same_ring_strict (f : ℝ → Frame p) (ζ : ℝ)
    (h : ∀ y, SourceRange (rankRef p y)) (hs : 0 < p.S0)
    (hη : 0 < p.η) (hnz : ζ ≠ 0)
    (read : AngularRead p f)
    (small : |p.S0 * ζ| < 7/15-Real.sqrt 3/16)
    (a : Gradient → Family p 2 ζ H)
    (phys : ∀ᶠ g in atTop, RingTrial f g (a g)) :
    ∀ᶠ g in (atTop : Filter Gradient), ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ y ∈ ringInterval,
      ((a g y).block e).det ≠ 0 ∧ 0 < ((a g y).computed e).det ∧
      intervalSq p.S0 ((a g y).computed e) < 0 := by
  have hd (y : ℝ) (_ : y ∈ ringInterval) :
      sourceLeadingHarmonicMinor 2 (f y).c₁ (f y).c₂ y ≠ 0 := by
    obtain ⟨hp,hl⟩ := geometry_minor f y (h y) hs read
    exact (hp.trans_le hl).ne'
  let O := {w : ℝ × Mat4 | 0 < w.2.det ∧ intervalSq p.S0 w.2 < 0}
  have op1 : IsOpen {w : ℝ × Mat4 | 0 < w.2.det} :=
    isOpen_lt continuous_const continuous_snd.matrix_det
  have op2 : IsOpen {w : ℝ × Mat4 | intervalSq p.S0 w.2 < 0} :=
    isOpen_lt ((interval_continuous p.S0).comp continuous_snd) continuous_const
  have op : IsOpen O := op1.inter op2
  exact ordered_ring_open f ζ isCompact_Icc h hη hd a phys O op
    (fun y _ => limit_strict f ζ y (h y) hs hη hnz read small)

def liftedC (M : M9) (b : Fin 9 → ℝ) : Mat4 :=
  materialNineSymmetricCoefficients (-(b ᵥ* M⁻¹))

theorem pack_continuous : Continuous materialNineSymmetricCoefficients := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [materialNineSymmetricCoefficients] <;> fun_prop

private theorem combine_two {X Y Z I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {l : Filter I} {x : I → X} {y : I → Y} {a : X} {b : Y}
    (f : X → Y → Z) (hf : Continuous (fun z : X × Y => f z.1 z.2))
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => f (x i) (y i)) l (𝓝 (f a b)) :=
  (hf.tendsto (a,b)).comp (hx.prodMk_nhds hy)

private theorem continuous_read {I : Type*} {l : Filter I} {M : I → M9} {b : I → Fin 9 → ℝ}
    {B : M9} {v : Fin 9 → ℝ} (hm : Tendsto M l (𝓝 B)) (hb : Tendsto b l (𝓝 v))
    (d : B.det ≠ 0) :
    (∀ᶠ w in l, (M w).det ≠ 0) ∧
    Tendsto (fun w => liftedC (M w) (b w)) l (𝓝 (liftedC B v)) := by
  obtain ⟨ev,inv⟩ := matrix_at hm d
  have ch : Continuous (fun x : (Fin 9 → ℝ) × M9 =>
      materialNineSymmetricCoefficients (-(x.1 ᵥ* x.2))) :=
    pack_continuous.comp ((continuous_fst.matrix_vecMul continuous_snd).neg)
  exact ⟨ev, combine_two (fun r D => materialNineSymmetricCoefficients (-(r ᵥ* D))) ch hb inv⟩

private theorem strict_open {I : Type*} {l : Filter I} {M : I → Mat4} {A : Mat4} {s : ℝ}
    (h : Tendsto M l (𝓝 A)) (d : 0 < A.det) (neg : intervalSq s A < 0) :
    ∀ᶠ w in l, 0 < (M w).det ∧ intervalSq s (M w) < 0 := by
  have dc : IsOpen {x : Mat4 | 0 < x.det} := isOpen_lt continuous_const continuous_id.matrix_det
  have ic : IsOpen {x : Mat4 | intervalSq s x < 0} :=
    isOpen_lt (interval_continuous s) continuous_const
  exact h.eventually ((dc.inter ic).mem_nhds (show A ∈ _ from ⟨d,neg⟩))

attribute [local irreducible] liftedC

/-- At nonzero temporal amplitude the measured block is no longer
singular. Joint continuity of the raw matrix and time row under spatial
tilt suffices to preserve all strict inequalities on the same ring. -/
theorem compact_tilt (S e : ℝ) (he : e ≠ 0)
    (M : ℝ × ℝ → M9) (b : ℝ × ℝ → Fin 9 → ℝ)
    (hc : ∀ y ∈ ringInterval, ContinuousAt M (0,y) ∧ ContinuousAt b (0,y))
    (ini : ∀ y ∈ ringInterval, (M (0,y)).det ≠ 0 ∧
      0 < (liftedC (M (0,y)) (b (0,y))).det ∧
      intervalSq S (liftedC (M (0,y)) (b (0,y))) < 0) :
    ∀ᶠ δ in 𝓝[≠] (0:ℝ), ∀ y ∈ ringInterval,
      (M (δ,y)).det ≠ 0 ∧ 0 < (liftedC (M (δ,y)) (b (δ,y))).det ∧
      intervalSq S (liftedC (M (δ,y)) (b (δ,y))) < 0 ∧ -(e*δ)/2 ≠ 0 := by
  apply uniform_of_local isCompact_Icc
  intro y hy
  obtain ⟨d,pos,neg⟩ := ini y hy
  let l := 𝓝[≠] (0:ℝ) ×ˢ 𝓝 y
  have le : l ≤ 𝓝 (0,y) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have hm := (hc y hy).1.tendsto.mono_left le
  have hb := (hc y hy).2.tendsto.mono_left le
  obtain ⟨ev,tc⟩ := continuous_read hm hb d
  have good := strict_open (s:=S) (A:=liftedC (M (0,y)) (b (0,y))) (M:=fun z => liftedC (M z) (b z)) (l:=l) tc pos neg
  have nz : ∀ᶠ z in l, z.1 ≠ 0 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [ev,good,nz] with z h1 h23 h4
  exact ⟨h1,h23.1,h23.2,div_ne_zero (neg_ne_zero.mpr (mul_ne_zero he h4)) (by norm_num)⟩

#print axioms same_ring_strict
#print axioms compact_tilt
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
