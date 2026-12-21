import Gravity.MaterialQuietActualAngular

/-! Actual coordinate first jet of the original launched harmonic
coefficients, distinguishing the physical radial/axial derivatives
from the large-gradient normalized columns. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialSecondJets

def actualLaunchSeedOne (n α : ℝ) (q : MovingInput) : ℝ :=
  (1+α*cx q)*Real.cos (n*cy q)/n

def actualLaunchSeedTwo (n α : ℝ) (q : MovingInput) : ℝ :=
  (1+α*cx q)*Real.sin (n*cy q)

def actualLaunchSeedThree (β : ℝ) (q : MovingInput) : ℝ := β*cz q

private theorem cxA (q : MovingInput) : AnalyticAt ℝ cx q :=
  analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
private theorem czA (q : MovingInput) : AnalyticAt ℝ cz q :=
  analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
private theorem cyA (q : MovingInput) : AnalyticAt ℝ cy q :=
  analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))

theorem actualLaunchSeedOne_diff (n α : ℝ) (q : MovingInput) :
    DifferentiableAt ℝ (actualLaunchSeedOne n α) q :=
  (((analyticAt_const.add (analyticAt_const.mul (cxA q))).mul
    (Real.analyticAt_cos.comp (analyticAt_const.mul (cyA q)))).div_const).differentiableAt

theorem actualLaunchSeedTwo_diff (n α : ℝ) (q : MovingInput) :
    DifferentiableAt ℝ (actualLaunchSeedTwo n α) q :=
  ((analyticAt_const.add (analyticAt_const.mul (cxA q))).mul
    (Real.analyticAt_sin.comp (analyticAt_const.mul (cyA q)))).differentiableAt

theorem actualLaunchSeedThree_diff (β : ℝ) (q : MovingInput) :
    DifferentiableAt ℝ (actualLaunchSeedThree β) q :=
  (analyticAt_const.mul (czA q)).differentiableAt

private theorem actual_native_line_rate (a b : ℝ) :
    HasDerivAt (fun s : ℝ=>a+s*b) b 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
  simpa using h

/-- All three exact directional coefficient derivatives of the
manuscript launch Y in actual native coordinates. -/
theorem original_actual_material_launch_harmonic_first_jet
    (n α β y dz dx dy : ℝ) :
    let q : MovingInput := ((0,0,0,y),0)
    let u := nativeQuietDirection 0 dz dx dy
    scalarPartial (actualLaunchSeedOne n α) u q =
         (α*dx*Real.cos (n*y)-n*dy*Real.sin (n*y))/n ∧
    scalarPartial (actualLaunchSeedTwo n α) u q =
         α*dx*Real.sin (n*y)+n*dy*Real.cos (n*y) ∧
    scalarPartial (actualLaunchSeedThree β) u q = β*dz := by
  intro q u
  have U : HasDerivAt (straight q u) u (0:ℝ) := by
    have H := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add q
    change HasDerivAt (straight q u) (1 • u) 0 at H
    simpa only [one_smul] using H
  have H1 := (actualLaunchSeedOne_diff n α q).hasFDerivAt.comp_hasDerivAt_of_eq
    0 U (by simp [straight])
  have H2 := (actualLaunchSeedTwo_diff n α q).hasFDerivAt.comp_hasDerivAt_of_eq
    0 U (by simp [straight])
  have H3 := (actualLaunchSeedThree_diff β q).hasFDerivAt.comp_hasDerivAt_of_eq
    0 U (by simp [straight])
  have P1 : (fun s=>actualLaunchSeedOne n α (straight q u s))=
      (fun s : ℝ=>(1+α*(s*dx))*Real.cos (n*(y+s*dy))/n) := by
    funext s
    dsimp only [q,u]
    rw [literal_quiet_straight]
    simp [actualLaunchSeedOne,cx,cy]
  have P2 : (fun s=>actualLaunchSeedTwo n α (straight q u s))=
      (fun s : ℝ=>(1+α*(s*dx))*Real.sin (n*(y+s*dy))) := by
    funext s
    dsimp only [q,u]
    rw [literal_quiet_straight]
    simp [actualLaunchSeedTwo,cx,cy]
  have P3 : (fun s=>actualLaunchSeedThree β (straight q u s))=
      (fun s : ℝ=>β*(s*dz)) := by
    funext s
    dsimp only [q,u]
    rw [literal_quiet_straight]
    simp [actualLaunchSeedThree,cz]
  have x0 : HasDerivAt (fun s : ℝ=> 1+α*(s*dx)) (α*dx) 0 :=
    (((actual_native_line_rate 0 dx).const_mul α).const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun _=>by simp))
  have y0 := (actual_native_line_rate y dy).const_mul n
  have z0 := (actual_native_line_rate 0 dz).const_mul β
  change HasDerivAt (fun s=>actualLaunchSeedOne n α (straight q u s))
    (scalarPartial (actualLaunchSeedOne n α) u q) 0 at H1
  change HasDerivAt (fun s=>actualLaunchSeedTwo n α (straight q u s))
    (scalarPartial (actualLaunchSeedTwo n α) u q) 0 at H2
  change HasDerivAt (fun s=>actualLaunchSeedThree β (straight q u s))
    (scalarPartial (actualLaunchSeedThree β) u q) 0 at H3
  rw [P1] at H1
  rw [P2] at H2
  rw [P3] at H3
  constructor
  · rw [H1.unique ((x0.fun_mul y0.cos).div_const n)]
    simp
    ring
  · constructor
    · rw [H2.unique (x0.fun_mul y0.sin)]
      simp
      ring
    · exact H3.unique (by simpa using z0)

#print axioms original_actual_material_launch_harmonic_first_jet
end SAQG.Sections.Gravity.MaterialGramConnection
