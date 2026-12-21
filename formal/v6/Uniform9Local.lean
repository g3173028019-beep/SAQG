import Uniform9Scaled
/-! From the divided physical columns to a joint limit of the actual
computed coefficient matrix. -/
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

theorem matrix_at {k : ℕ} {I : Type*} {l : Filter I}
    {A : I → Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (t : Tendsto A l (𝓝 B)) (d : B.det ≠ 0) :
    (∀ᶠ i in l, (A i).det ≠ 0) ∧ Tendsto (fun i => (A i)⁻¹) l (𝓝 B⁻¹) := by
  have c : Continuous (fun a : Matrix (Fin k) (Fin k) ℝ => a.det) := continuous_id.matrix_det
  have h : ContinuousAt Ring.inverse B.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_id.inv₀ d
  exact ⟨t.eventually (c.continuousAt.eventually_ne d), (continuousAt_matrix_inv B h).tendsto.comp t⟩

theorem unscale (A D : M9) (b : Fin 9 → ℝ) (hd : (A * D).det ≠ 0) :
    b ᵥ* D ᵥ* (A*D)⁻¹ = b ᵥ* A⁻¹ := by
  have dA := left_ne_zero_of_mul (show A.det*D.det ≠ 0 by rw [← det_mul]; exact hd)
  have e : b ᵥ* A⁻¹ ᵥ* (A*D) = b ᵥ* D := by
    rw [vecMul_vecMul,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr dA),Matrix.one_mul]
  rw [← e,vecMul_vecMul _ (A*D),mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),vecMul_one]

def pickTime (w : Fin 9 → ℝ) : Time :=
  actualSourceMixedTimeCoefficients (materialNineSymmetricCoefficients (-w))

theorem pickTime_cont : Continuous pickTime := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pickTime,actualSourceMixedTimeCoefficients,materialNineSymmetricCoefficients] <;>
    fun_prop

def frontTime (a : Experiment p n y ζ H) : Time :=
  pickTime (capRhs a ᵥ* (capMatrix a)⁻¹)

theorem local_readback (a : Family p n ζ H) (h : SourceRange (rankRef p y))
    (c : ∀ y, (a y).OnCut) (u : SmoothRows a)
    (d : ((a y).b.mixedJet (a y).E).det ≠ 0) :
    (∀ᶠ z in punct y, ((a z.2).block z.1).det ≠ 0) ∧
    Tendsto (fun z : ℝ × ℝ => (a z.2).computed z.1)
      (punct y) (𝓝 (recover (quiet p y) (frontTime (a y)))) := by
  obtain ⟨m,b⟩ := scaled_block a h c u
  obtain ⟨mi,mt⟩ := matrix_at m (cap_rank (a y) h d)
  have rank : ∀ᶠ z in punct y, ((a z.2).block z.1).det ≠ 0 := by
    filter_upwards [mi] with z hz
    rw [det_mul] at hz
    exact left_ne_zero_of_mul hz
  refine ⟨rank,?_⟩
  have e := (u.spatial y).tendsto.mono_left (punct_base y)
  change Tendsto _ _ (𝓝 ((a y).rows 0)) at e
  rw [spatial_spine a h (c y) u] at e
  have e6 := (matrix_at ((six_cont.tendsto _).comp e) (quiet_nonsingular p y h)).1
  have cv : Continuous (fun z : (Fin 9 → ℝ) × M9 => pickTime (z.1 ᵥ* z.2)) :=
    pickTime_cont.comp (continuous_fst.matrix_vecMul continuous_snd)
  have t := (cv.tendsto _).comp (b.prodMk_nhds mt)
  have T : Tendsto (fun z : ℝ × ℝ => actualSourceMixedTimeCoefficients ((a z.2).computed z.1))
      (punct y) (𝓝 (frontTime (a y))) := by
    apply t.congr'
    filter_upwards [mi] with z hz
    exact congrArg pickTime (unscale _ _ ((a z.2).b0 z.1) hz)
  apply (recover_limit (quiet_nonsingular p y h) e T).congr'
  filter_upwards [rank,e6] with z hr hs
  exact (physical_readback p.κ (movingLaboratory p ∘ (a z.2).X z.1)
    (movingU p ∘ (a z.2).X z.1) (movingInv p ∘ (a z.2).X z.1)
    (a z.2).q (a z.2).d ((a z.2).A z.1) hr hs).symm

def finiteTarget (p : ChartParameters) (n : ℕ) (y ζ c₁ c₂ η : ℝ) (X Z : M3r)
    (g : Gradient) : Mat4 :=
  recover (quiet p y) (finiteGradientTimeSolve (sourceLeadingMixedHarmonic n c₁ c₂ η y)
    X Z (sourceLeadingTimeForcing n ζ y) (g.1⁻¹,g.2⁻¹))

theorem joint_fixed (a : Family p n ζ H) (h : SourceRange (rankRef p y))
    (c : ∀ y, (a y).OnCut) (u : SmoothRows a)
    (g : Gradient) (c₁ c₂ η : ℝ) (X Z : M3r) (hα : g.1 ≠ 0) (hβ : g.2 ≠ 0)
    (hL : (Template n y c₁ c₂ η X Z g).det ≠ 0)
    (hRate : (a y).b.mixedJet (a y).E = Template n y c₁ c₂ η X Z g *
      actualSourceGradientMatrix g.1 g.2) :
    (∀ᶠ z in punct y, ((a z.2).block z.1).det ≠ 0) ∧
    Tendsto (fun z : ℝ × ℝ => (a z.2).computed z.1)
      (punct y) (𝓝 (finiteTarget p n y ζ c₁ c₂ η X Z g)) := by
  have d : ((a y).b.mixedJet (a y).E).det ≠ 0 := by
    rw [hRate,det_mul]
    exact mul_ne_zero hL (Matrix.det_ne_zero_of_left_inverse
      (time_gradient_inverse_exact _ _ hα hβ))
  obtain ⟨r,t⟩ := local_readback a h c u d
  have v := (a y).fixed h (c y) g.1 g.2 c₁ c₂ η X Z hα hβ hL hRate
  have I : recover (quiet p y) (frontTime (a y)) = finiteTarget p n y ζ c₁ c₂ η X Z g :=
    tendsto_nhds_unique (t.comp (slice_punct y)) v
  rw [I] at t
  exact ⟨r,t⟩

#print axioms joint_fixed

end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9

