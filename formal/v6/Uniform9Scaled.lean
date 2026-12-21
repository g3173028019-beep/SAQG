import Uniform9Rows
/-! Exact column-scaled nine-row problem. Its limiting determinant is
nonzero from the two independently computed physical minors. -/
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


variable {n : ℕ} {ζ y : ℝ}

abbrev Family (p : ChartParameters) (n : ℕ) (ζ : ℝ) (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℝ H] := ∀ y : ℝ, Experiment p n y ζ H

structure SmoothRows (a : Family p n ζ H) : Prop where
  spatial : ∀ y, ContinuousAt (fun z : ℝ × ℝ => (a z.2).rows z.1) (spine y)
  last : ∀ y (j : Fin 3) i k, ContDiffAt ℝ 1
    (fun z : ℝ × ℝ => (a z.2).raw z.1 (Fin.natAdd 6 j) i k) (spine y)

theorem spatial_spine (a : Family p n ζ H) (h : SourceRange (rankRef p y))
    (c : (a y).OnCut) (u : SmoothRows a) :
    (a y).rows 0 = quiet p y :=
  tendsto_nhds_unique ((u.spatial y).tendsto.comp ((slice_punct y).mono_right (punct_base y)))
    ((a y).spatial h c)

theorem quiet_cont (a : Family p n ζ H) (h : ∀ y, SourceRange (rankRef p y))
    (c : ∀ y, (a y).OnCut) (u : SmoothRows a) :
    Continuous (quiet p) := by
  have e : quiet p = fun y => (a y).rows 0 :=
    funext fun y => (spatial_spine a (h y) (c y) u).symm
  rw [e]
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (u.spatial y).comp (f:=spine) (continuousAt_const.prodMk continuousAt_id)

def divColumn (e : ℝ) : Fin 9 → ℝ :=
  Fin.addCases (m:=6) (n:=3) (fun _ => 1) (fun _ => e⁻¹)

def capColumn (a : Experiment p n y ζ H) : Fin 9 → Mat4 :=
  Fin.addCases (m:=6) (n:=3) (quiet p y) (jetRead n ζ y (a.b.mixedJet a.E))

def capMatrix (a : Experiment p n y ζ H) : M9 :=
  Matrix.of fun i j => capColumn a j (materialNineMetricPair i).1 (materialNineMetricPair i).2

def Experiment.b0 (a : Experiment p n y ζ H) (e : ℝ) : Fin 9 → ℝ :=
  fun j => a.raw e j 0 0

def capRhs (a : Experiment p n y ζ H) : Fin 9 → ℝ :=
  fun j => capColumn a j 0 0

theorem scaled_column (a : Family p n ζ H)
    (h : SourceRange (rankRef p y)) (c : ∀ z, (a z).OnCut) (u : SmoothRows a)
    (j : Fin 9) (i k : Fin 4) :
    Tendsto (fun z : ℝ × ℝ => divColumn z.1 j * (a z.2).raw z.1 j i k)
      (punct y) (𝓝 (capColumn (a y) j i k)) := by
  cases j using Fin.addCases (m:=6) (n:=3) with
  | left j =>
    simp only [divColumn,capColumn,Fin.addCases_left,one_mul]
    have e := (u.spatial y).tendsto.mono_left (punct_base y)
    change Tendsto _ _ (𝓝 ((a y).rows 0)) at e
    rw [spatial_spine a h (c y) u] at e
    exact ((continuous_id.matrix_elem (m:=Fin 4) (n:=Fin 4) i k).tendsto _).comp
      (tendsto_pi_nhds.mp e j)
  | right j =>
    simp only [divColumn,capColumn,Fin.addCases_right]
    exact joint_divided _ _ (fun x => u.last x j i k)
      (fun x => (a x).last_scaled (c x) j i k) y

theorem scaled_block (a : Family p n ζ H)
    (h : SourceRange (rankRef p y)) (c : ∀ z, (a z).OnCut) (u : SmoothRows a) :
    Tendsto (fun z : ℝ × ℝ => (a z.2).block z.1 * diagonal (divColumn z.1))
      (punct y) (𝓝 (capMatrix (a y))) ∧
    Tendsto (fun z : ℝ × ℝ => (a z.2).b0 z.1 ᵥ* diagonal (divColumn z.1))
      (punct y) (𝓝 (capRhs (a y))) := by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply (scaled_column a h c u j (materialNineMetricPair i).1 (materialNineMetricPair i).2).congr'
    exact Eventually.of_forall fun z => (mul_comm _ _).trans (Matrix.mul_diagonal (divColumn z.1) ((a z.2).block z.1) i j).symm
  · apply tendsto_pi_nhds.mpr
    intro j
    apply (scaled_column a h c u j 0 0).congr'
    exact Eventually.of_forall fun z => (mul_comm _ _).trans (Matrix.vecMul_diagonal ((a z.2).b0 z.1) (divColumn z.1) j).symm

omit [CompleteSpace H] in
theorem cap_rank (a : Experiment p n y ζ H)
    (h : SourceRange (rankRef p y)) (d : (a.b.mixedJet a.E).det ≠ 0) :
    (capMatrix a).det ≠ 0 := by
  refine rank_nine _ _ ((-2:ℝ) • (a.b.mixedJet a.E)ᵀ) ?_ ?_ ?_ (quiet_nonsingular p y h) ?_
  · intro i j
    simp only [capMatrix,Matrix.of_apply,capColumn,Fin.addCases_left]
    fin_cases i <;> rfl
  · intro i j
    simp only [capMatrix,Matrix.of_apply,capColumn,Fin.addCases_right]
    fin_cases i <;> rfl
  · intro i j
    simp only [capMatrix,Matrix.of_apply,capColumn,Fin.addCases_right]
    fin_cases i <;> rfl
  · rw [det_smul,det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) d

#print axioms scaled_block
#print axioms cap_rank

end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9

