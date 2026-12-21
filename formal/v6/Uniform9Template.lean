import Uniform9Local
/-! The angular continuity used at large gradients can be reconstructed
from three finite preparations. No postulate on the limiting C is needed. -/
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


variable {n : ℕ} {ζ : ℝ}

theorem boundary_cont (f : ℝ × ℝ → ℝ) (d : ℝ → ℝ)
    (t : ∀ y, Tendsto f (punct y) (𝓝 (d y))) : Continuous d := by
  rw [continuous_iff_continuousAt]
  intro y s hs
  obtain ⟨C,hC,cC,cs⟩ := exists_mem_nhds_isClosed_subset hs
  obtain ⟨U,hU,V,hV,uv⟩ := mem_prod_iff.mp (t y hC)
  change d ⁻¹' s ∈ 𝓝 y
  refine mem_of_superset hV ?_
  intro v hv
  apply cs
  exact cC.mem_of_tendsto ((t v).comp (slice_punct v))
    (mem_of_superset hU (fun e he => uv (show (e,v) ∈ U ×ˢ V from ⟨he,hv⟩)))

theorem jet_cont (a : Family p n ζ H) (c : ∀ y, (a y).OnCut) (u : SmoothRows a) :
    Continuous (fun y => (a y).b.mixedJet (a y).E) := by
  apply continuous_matrix
  intro i k
  have v : Continuous (fun y => (-2:ℝ) * ((a y).b.mixedJet (a y).E) i k) :=
    boundary_cont (fun z => z.1⁻¹ * (a z.2).raw z.1 (Fin.natAdd 6 i) 0 k.succ) _
      (joint_divided _ _ (fun y => u.last y i 0 k.succ)
        (fun y => (a y).last_scaled (c y) i 0 k.succ))
  have e (y : ℝ) : (-2:ℝ)⁻¹ * (-2 * ((a y).b.mixedJet (a y).E) i k) =
      ((a y).b.mixedJet (a y).E) i k := inv_mul_cancel_left₀ (by norm_num) _
  simpa only [e] using v.const_mul ((-2:ℝ)⁻¹)

def ringL (f : ℝ → Frame p) (y : ℝ) : M3r :=
  sourceLeadingMixedHarmonic 2 (f y).c₁ (f y).c₂ ((f y).aux y) y

def ringT (f : ℝ → Frame p) (g : Gradient) (y : ℝ) : M3r :=
  actualHarmonicGradientTemplate (ringL f y) ((f y).mat y 0) ((f y).mat y 1) g.1⁻¹ g.2⁻¹

def ringSolve (f : ℝ → Frame p) (ζ : ℝ) (g : Gradient) (y : ℝ) : Mat4 :=
  finiteTarget p 2 y ζ (f y).c₁ (f y).c₂ ((f y).aux y) ((f y).mat y 0) ((f y).mat y 1) g

def ringLimit (f : ℝ → Frame p) (ζ y : ℝ) : Mat4 :=
  limitMatrix p 2 y ζ (f y).c₁ (f y).c₂

def RingTrial (f : ℝ → Frame p) (g : Gradient) (a : Family p 2 ζ H) : Prop :=
  SmoothRows a ∧ ∀ y, ∃ c : Preparation p, Prepared (f y) y ζ g (a y) c

omit [CompleteSpace H] in
theorem trial_ready (f : ℝ → Frame p) (g : Gradient) (a : Family p 2 ζ H)
    (phys : RingTrial f g a) (hg : (1,1) ≤ g) (y : ℝ) :
    (a y).OnCut ∧ (a y).b.mixedJet (a y).E = ringT f g y * actualSourceGradientMatrix g.1 g.2 := by
  obtain ⟨c,hc⟩ := phys.2 y
  have h := ready (f y) y ζ hc (ne_of_gt (zero_lt_one.trans_le hg.1))
    (ne_of_gt (zero_lt_one.trans_le hg.2))
  simpa only [Template,ringT,ringL,Nat.cast_ofNat] using h

theorem ringT_cont (f : ℝ → Frame p) (g : Gradient) (a : Family p 2 ζ H)
    (phys : RingTrial f g a) (hg : (1,1) ≤ g) : Continuous (ringT f g) := by
  have hi := mul_eq_one_comm.mp (time_gradient_inverse_exact _ _
    (ne_of_gt (zero_lt_one.trans_le hg.1)) (ne_of_gt (zero_lt_one.trans_le hg.2)))
  have c := jet_cont a (fun y => (trial_ready f g a phys hg y).1) phys.1
  have e : ringT f g = fun y => (a y).b.mixedJet (a y).E * actualSourceGradientMatrix g.1⁻¹ g.2⁻¹ := by
    funext y
    rw [(trial_ready f g a phys hg y).2,Matrix.mul_assoc,hi,Matrix.mul_one]
  rw [e]
  exact c.matrix_mul continuous_const

theorem three_trials (L X Z : ℝ → M3r)
    (h : ∀ᶠ g in (atTop : Filter Gradient),
      Continuous (fun y => actualHarmonicGradientTemplate (L y) (X y) (Z y) g.1⁻¹ g.2⁻¹)) :
    Continuous L ∧ Continuous X ∧ Continuous Z := by
  obtain ⟨v,hv⟩ := eventually_atTop.mp h
  let a := max v.1 1
  let b := max v.2 1
  have ha : 0 < a := zero_lt_one.trans_le (le_max_right ..)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_right ..)
  have c := hv (a,b) ⟨le_max_left ..,le_max_left ..⟩
  have cx := hv (2*a,b) ⟨(show v.1 ≤ a from le_max_left ..).trans (by change a ≤ 2*a; linarith),
    le_max_left ..⟩
  have cz := hv (a,2*b) ⟨le_max_left ..,(show v.2 ≤ b from le_max_left ..).trans
    (by change b ≤ 2*b; linarith)⟩
  simp only [actualHarmonicGradientTemplate] at c cx cz
  have x : Continuous X := by
    have u := (continuous_const (y:=2*a)).smul (c.sub cx)
    convert u using 1
    ext y i j
    simp [Matrix.sub_apply,Matrix.smul_apply]
    field_simp
    ring
  have z : Continuous Z := by
    have u := (continuous_const (y:=2*b)).smul (c.sub cz)
    convert u using 1
    ext y i j
    simp [Matrix.sub_apply,Matrix.smul_apply]
    field_simp
    ring
  refine ⟨?_,x,z⟩
  have w := (c.sub ((continuous_const (y:=b⁻¹)).smul z)).sub ((continuous_const (y:=a⁻¹)).smul x)
  convert w using 1
  funext y
  simp

#print axioms three_trials

end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9

