import Gravity.MaterialActualLaunchHarmonicJet
import Gravity.MaterialActualMovingConnectionJet

/-! Exact physical covariant first jet of the launched three-field seed,
including the genuine radial and axial derivative corrections. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialSecondJets SAQG.Sections.Gravity.QuietAnalyticChart

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem differentiableMaterialTest_add_actual (X Y : H→Tangent) (q : H)
    (hX : DifferentiableMaterialTest X q) (hY : DifferentiableMaterialTest Y q) :
    DifferentiableMaterialTest (fun x=>X x+Y x) q :=
  ⟨fun i=>(hX.1 i).add (hY.1 i),hX.2.add hY.2⟩

theorem differentiableMaterialTest_smul_actual (m : H→ℝ) (X : H→Tangent) (q : H)
    (hm : DifferentiableAt ℝ m q) (hX : DifferentiableMaterialTest X q) :
    DifferentiableMaterialTest (fun x=>m x • X x) q := by
  refine ⟨fun i=>hm.mul (hX.1 i),?_⟩
  change DifferentiableAt ℝ (fun x=>m x • (X x).2) q
  exact (hm.hasFDerivAt.fun_smul hX.2.hasFDerivAt).differentiableAt

theorem actual_material_connection_add (U Ui : H→M3) (X Y : H→Tangent)
    (d q : H) (hX : DifferentiableMaterialTest X q) (hY : DifferentiableMaterialTest Y q) :
    covariant U Ui (fun x=>X x+Y x) d q=covariant U Ui X d q+covariant U Ui Y d q := by
  have T := actual_material_connection_launch_product U Ui X Y (fun _ : H=>(1:ℝ)) 1 d q
    hX hY (differentiableAt_const 1)
  simpa [scalarPartial] using T

theorem actual_material_connection_smul (U Ui : H→M3) (X : H→Tangent)
    (m : H→ℝ) (d q : H) (hX : DifferentiableMaterialTest X q)
    (hm : DifferentiableAt ℝ m q) :
    covariant U Ui (fun x=>m x • X x) d q=
      scalarPartial m d q • X q + m q • covariant U Ui X d q := by
  have T := actual_material_connection_launch_product U Ui X X m 0 d q hX hX hm
  simpa only [zero_smul,add_zero] using T

def actualJointHarmonicLaunch
    (n α β : ℝ) (E₁ E₂ E₃ : MovingInput→Tangent) : MovingInput→Tangent :=
  fun q=> (actualLaunchSeedOne n α q • E₁ q + actualLaunchSeedTwo n α q • E₂ q) +
    actualLaunchSeedThree β q • E₃ q

theorem actual_joint_harmonic_launch_differentiable
    (n α β : ℝ) (E₁ E₂ E₃ : MovingInput→Tangent) (q : MovingInput)
    (h₁ : DifferentiableMaterialTest E₁ q) (h₂ : DifferentiableMaterialTest E₂ q)
    (h₃ : DifferentiableMaterialTest E₃ q) :
    DifferentiableMaterialTest (actualJointHarmonicLaunch n α β E₁ E₂ E₃) q :=
  differentiableMaterialTest_add_actual _ _ _
    (differentiableMaterialTest_add_actual _ _ _
      (differentiableMaterialTest_smul_actual _ _ _ (actualLaunchSeedOne_diff n α q) h₁)
      (differentiableMaterialTest_smul_actual _ _ _ (actualLaunchSeedTwo_diff n α q) h₂))
    (differentiableMaterialTest_smul_actual _ _ _ (actualLaunchSeedThree_diff β q) h₃)

/-- Entire literal source launch: the physical connection sees the
ordinary coefficient jet plus bona fide covariant frame derivatives.
All nonleading terms in the x/z columns are independent of α and β. -/
theorem original_actual_harmonic_launch_covariant_first_jet
    (n α β y dz dx dy : ℝ) (U Ui : MovingInput→M3)
    (E₁ E₂ E₃ : MovingInput→Tangent) :
    let q : MovingInput := ((0,0,0,y),0)
    let d := nativeQuietDirection 0 dz dx dy
    DifferentiableMaterialTest E₁ q → DifferentiableMaterialTest E₂ q →
    DifferentiableMaterialTest E₃ q →
    covariant U Ui (actualJointHarmonicLaunch n α β E₁ E₂ E₃) d q =
      (((α*dx*Real.cos (n*y)-n*dy*Real.sin (n*y))/n) • E₁ q +
        (Real.cos (n*y)/n) • covariant U Ui E₁ d q) +
      ((α*dx*Real.sin (n*y)+n*dy*Real.cos (n*y)) • E₂ q +
        Real.sin (n*y) • covariant U Ui E₂ d q) + (β*dz) • E₃ q := by
  intro q d h₁ h₂ h₃
  let b₁ := actualLaunchSeedOne n α
  let b₂ := actualLaunchSeedTwo n α
  let b₃ := actualLaunchSeedThree β
  let V₁ := fun q=>b₁ q • E₁ q
  let V₂ := fun q=>b₂ q • E₂ q
  let V₃ := fun q=>b₃ q • E₃ q
  have d₁ := actualLaunchSeedOne_diff n α q
  have d₂ := actualLaunchSeedTwo_diff n α q
  have d₃ := actualLaunchSeedThree_diff β q
  have v₁ : DifferentiableMaterialTest V₁ q := differentiableMaterialTest_smul_actual b₁ E₁ q d₁ h₁
  have v₂ : DifferentiableMaterialTest V₂ q := differentiableMaterialTest_smul_actual b₂ E₂ q d₂ h₂
  have v₃ : DifferentiableMaterialTest V₃ q := differentiableMaterialTest_smul_actual b₃ E₃ q d₃ h₃
  have v₁₂ := differentiableMaterialTest_add_actual V₁ V₂ q v₁ v₂
  have D := original_actual_material_launch_harmonic_first_jet n α β y dz dx dy
  change covariant U Ui (fun q=>V₁ q+V₂ q+V₃ q) d q = _
  rw [actual_material_connection_add U Ui _ V₃ d q v₁₂ v₃,
    actual_material_connection_add U Ui V₁ V₂ d q v₁ v₂,
    actual_material_connection_smul U Ui E₁ b₁ d q h₁ d₁,
    actual_material_connection_smul U Ui E₂ b₂ d q h₂ d₂,
    actual_material_connection_smul U Ui E₃ b₃ d q h₃ d₃]
  change scalarPartial b₁ d q = _ ∧ scalarPartial b₂ d q = _ ∧ scalarPartial b₃ d q = _ at D
  rw [D.1,D.2.1,D.2.2]
  have B₁ : b₁ q=Real.cos (n*y)/n := by simp [b₁,q,actualLaunchSeedOne,cx,cy]
  have B₂ : b₂ q=Real.sin (n*y) := by simp [b₂,q,actualLaunchSeedTwo,cx,cy]
  have B₃ : b₃ q=0 := by simp [b₃,q,actualLaunchSeedThree,cz]
  rw [B₁,B₂,B₃,zero_smul,add_zero]

#print axioms actual_joint_harmonic_launch_differentiable
#print axioms original_actual_harmonic_launch_covariant_first_jet
end SAQG.Sections.Gravity.MaterialGramConnection
