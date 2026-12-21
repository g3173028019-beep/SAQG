import Gravity.MaterialActualMovingFrameCorrection
import Mathlib.Topology.Instances.Matrix

/-! The honest ε-rescaled launch matrix in §9, extending continuously
through zero without division by ε. Its finite nonzero-amplitude rank
persists uniformly around the fixed prepared ring if the actual leading
geometric rows are uniformly nondegenerate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Matrix Metric
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection

def materialMixedLaunchTemplate (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (Ynorm ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A - (ε^2/(2*(1+ε^2*Ynorm))) • B

@[simp] theorem materialMixedLaunchTemplate_zero
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (Ynorm : ℝ) :
    materialMixedLaunchTemplate A B Ynorm 0=A := by
  simp [materialMixedLaunchTemplate]

/-- The factored finite jet's actual determinant has the missing
third power of the launch amplitude. Its nonzero rank is not obtained
by division at ε=0. -/
theorem original_actual_material_mixed_launch_determinant
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (Ynorm ε : ℝ) :
    (ε • materialMixedLaunchTemplate A B Ynorm ε).det =
      ε^3*(materialMixedLaunchTemplate A B Ynorm ε).det := by
  rw [Matrix.det_smul]
  simp

/-- Uniform nonzero-amplitude determinant around the full compact
registered angular range. A is the exact leading readout; its rank
is a genuine separate strict geometry condition. -/
theorem original_actual_material_mixed_rank_persists_on_circle
    (A B : ℝ→Matrix (Fin 3) (Fin 3) ℝ) (Ynorm : ℝ→ℝ)
    (hA : Continuous A) (hB : Continuous B) (hY : Continuous Ynorm)
    (hPos : ∀ y, 0≤Ynorm y)
    (hRank : ∀ y∈Icc (0:ℝ) (2*Real.pi),(A y).det≠0) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ → ∀ y ∈ Icc (0:ℝ) (2*Real.pi),
      (ε • materialMixedLaunchTemplate (A y) (B y) (Ynorm y) ε).det≠0 := by
  let K := Icc (0:ℝ) (2*Real.pi)
  let F := fun p : ℝ×ℝ=>(materialMixedLaunchTemplate (A p.2) (B p.2) (Ynorm p.2) p.1).det
  have FC : Continuous F := by
    have s2 : Continuous (fun p : ℝ×ℝ=>p.1^2) := continuous_fst.pow 2
    have sN : Continuous (fun p : ℝ×ℝ=>Ynorm p.2) := hY.comp continuous_snd
    have d0 : ∀ p : ℝ×ℝ, 2*(1+p.1^2*Ynorm p.2)≠0 := fun p=>by
      have pp := hPos p.2
      positivity
    have Q : Continuous (fun p : ℝ×ℝ=>p.1^2/(2*(1+p.1^2*Ynorm p.2))) :=
      s2.div (continuous_const.mul (continuous_const.add (s2.mul sN))) d0
    unfold F materialMixedLaunchTemplate
    exact ((hA.comp continuous_snd).sub (Q.smul (hB.comp continuous_snd))).matrix_det
  let S := (Icc (-1:ℝ) 1 ×ˢ K) ∩ F ⁻¹' ({0}:Set ℝ)
  have SC : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_singleton.preimage FC)
  have BadClosed : IsClosed (Prod.fst '' S) := (SC.image continuous_fst).isClosed
  have zeroGood : (0:ℝ)∉ Prod.fst '' S := by
    rintro ⟨⟨x,y⟩,⟨⟨_hx,hy⟩,hF⟩,x0⟩
    change x=0 at x0
    subst x
    apply hRank y hy
    simpa [F] using hF
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp BadClosed.isOpen_compl (0:ℝ) zeroGood
  refine ⟨min r 1,lt_min hr zero_lt_one,?_⟩
  intro ε hε hεr y hy
  have er : |ε|<r := hεr.trans_le (min_le_left _ _)
  have e1 : |ε|≤1 := hεr.le.trans (min_le_right _ _)
  have he0 : ε≠0 := abs_pos.mp hε
  rw [original_actual_material_mixed_launch_determinant]
  exact mul_ne_zero (pow_ne_zero _ he0) (fun hh=>by
    have M : ε∈ball (0:ℝ) r := by simpa [mem_ball,Real.dist_eq] using er
    have nBad := hrB M
    apply nBad
    exact ⟨(ε,y),⟨⟨abs_le.mp e1,hy⟩,hh⟩,rfl⟩)

#print axioms original_actual_material_mixed_launch_determinant
#print axioms original_actual_material_mixed_rank_persists_on_circle
end SAQG.Sections.Gravity.MaterialGramConnection
