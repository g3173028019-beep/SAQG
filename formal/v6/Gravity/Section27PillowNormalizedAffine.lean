import Gravity.Section27PillowSmoothLiftAt
import Gravity.Section27PillowEdgeReadback

/-! Smooth actual normalized chart frames and their literal affine
inverses, reusable for arbitrary smooth source readout. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Complex Function Filter
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1250000

def pillowNormalizedAffine (swap s : Bool) (c : Plane) (z : ℂ) : Plane :=
  if swap then ![c 0+sheetSign s*z.im/32,c 1+z.re/32]
  else ![c 0+z.re/32,c 1+sheetSign s*z.im/32]

def pillowNormalizedAffineInv (swap s : Bool) (c : Plane) (x : Plane) : ℂ :=
  if swap then ⟨32*(x 1-c 1),sheetSign s*32*(x 0-c 0)⟩
  else ⟨32*(x 0-c 0),sheetSign s*32*(x 1-c 1)⟩

theorem pillow_normalized_affine_inverse_right (swap s : Bool) (c : Plane) (x : Plane) :
    pillowNormalizedAffine swap s c (pillowNormalizedAffineInv swap s c x)=x := by
  funext i
  cases swap <;> cases s <;> fin_cases i <;>
    simp [pillowNormalizedAffine,pillowNormalizedAffineInv,sheetSign]

theorem pillow_normalized_affine_inverse_left (swap s : Bool) (c : Plane) (z : ℂ) :
    pillowNormalizedAffineInv swap s c (pillowNormalizedAffine swap s c z)=z := by
  apply Complex.ext <;> cases swap <;> cases s <;>
    simp [pillowNormalizedAffine,pillowNormalizedAffineInv,sheetSign] <;> ring

theorem pillow_normalized_affine_inv_smooth (swap s : Bool) (c : Plane) :
    ContDiff ℝ ∞ (pillowNormalizedAffineInv swap s c) := by
  cases swap
  · change ContDiff ℝ ∞ (fun x : Plane =>
      Complex.equivRealProdCLM.symm
        (32*(x 0-c 0),sheetSign s*32*(x 1-c 1)))
    apply Complex.equivRealProdCLM.symm.contDiff.comp
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Plane =>
      Complex.equivRealProdCLM.symm
        (32*(x 1-c 1),sheetSign s*32*(x 0-c 0)))
    apply Complex.equivRealProdCLM.symm.contDiff.comp
    fun_prop

theorem actual_pillow_normalized_face_affine (s : Bool) (z : ℂ) :
    pillowFacePlane s (branchPair z) = pillowNormalizedAffine false s ![1/4,sheetSign s/4] z := by
  funext i
  cases s <;> fin_cases i <;>
    norm_num [pillowFacePlane,branchPair,pillowNormalizedAffine,sheetSign] <;> ring

theorem actual_pillow_normalized_edge_affine (axis side : Bool) (z : ℂ) :
    pillowEdgePlane axis side (branchPair z)=pillowNormalizedAffine axis (!side)
      (if axis then ![pillowCornerCentreCoord side,1/4]
        else ![1/4,pillowCornerCentreCoord side]) z := by
  funext i
  cases axis <;> cases side <;> fin_cases i <;>
    norm_num [pillowEdgePlane,branchPair,pillowNormalizedAffine,sheetSign,pillowCornerCentreCoord] <;> ring

theorem actual_pillow_normalized_branch_affine (w : Bool×Bool) (z : ℂ) :
    pillowOrientedPlane w z=pillowNormalizedAffine false (w.1 == w.2) (pillowPlaneCentre w) z := by
  funext i
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> fin_cases i <;>
    norm_num [pillowOrientedPlane,pillowLocalPlane,pillowCornerParity,pillowPlaneCentre,
      pillowCornerCentreCoord,pillowNormalizedAffine,sheetSign]

theorem actual_periodic_physical_readout_smooth_from_affine_chart
    (P : ℝ×FourCoreScreen→ℝ) (f : ℂ→FourCoreScreen)
    (swap s : Bool) (c : Plane) (t : ℝ) (z : ℂ)
    (E : ∀ᶠ u in 𝓝 z,
      actualPillowPhysicalCover (wrap (pillowNormalizedAffine swap s c u))=f u)
    (C : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ=>P (a.1,f a.2)) (t,z)) :
    ContDiffAt ℝ ∞ (physicalPeriodicReadout P) (t,pillowNormalizedAffine swap s c z) := by
  apply actual_periodic_physical_readout_smooth_from_local_chart P f
    (pillowNormalizedAffine swap s c) (pillowNormalizedAffineInv swap s c) t z _
  · exact pillow_normalized_affine_inverse_left swap s c z
  · exact (pillow_normalized_affine_inv_smooth swap s c).contDiffAt
  · exact Eventually.of_forall (pillow_normalized_affine_inverse_right swap s c)
  · exact E
  · exact C

#print axioms pillow_normalized_affine_inverse_right
#print axioms pillow_normalized_affine_inverse_left
#print axioms pillow_normalized_affine_inv_smooth
#print axioms actual_pillow_normalized_face_affine
#print axioms actual_pillow_normalized_edge_affine
#print axioms actual_pillow_normalized_branch_affine
#print axioms actual_periodic_physical_readout_smooth_from_affine_chart
end
end SAQG.Full.Gravity.ProductScreen

