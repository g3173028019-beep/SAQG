import Foundation.WessZuminoSU3PoleSmooth

/-! Ambient smoothness of the explicit SU(3) matrix lift, separated
from the smooth stereographic scalar coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def su3PoleParameter (p : ℝ × Mat3) : ℝ × SU3Column :=
  (p.1,su3LastColumn p.2)

theorem su3PoleParameter_contDiff (n : WithTop ℕ∞) :
    ContDiff ℝ n su3PoleParameter := by
  have h : ContDiff ℝ n su3LastColumn := su3LastColumnCLM.contDiff
  exact contDiff_fst.prodMk (h.comp contDiff_snd)

def su3PoleDeformOpen : Set (ℝ × Mat3) :=
  (fun p : ℝ × Mat3 => su3LastColumn p.2) ⁻¹' su3StereoOpen

noncomputable def su3PoleDeformBase (p : ℝ × Mat3) : SU3Column :=
  su3StereoContract p.1 (su3LastColumn p.2)

theorem su3PoleDeformBase_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n su3PoleDeformBase su3PoleDeformOpen := by
  change ContDiffOn ℝ n
    ((fun p : ℝ × SU3Column => su3StereoContract p.1 p.2) ∘ su3PoleParameter)
    (su3PoleParameter ⁻¹' (Prod.snd ⁻¹' su3StereoOpen))
  exact ContDiffOn.comp
    (s := su3PoleParameter ⁻¹' (Prod.snd ⁻¹' su3StereoOpen))
    (t := (Prod.snd : ℝ × SU3Column → SU3Column) ⁻¹' su3StereoOpen)
    (g := fun p : ℝ × SU3Column => su3StereoContract p.1 p.2)
    (f := su3PoleParameter)
    (su3StereoContract_contDiffOn n) (su3PoleParameter_contDiff n).contDiffOn
    (fun _ h => h)

theorem su3PoleDeformSection_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (su3PoleSection ∘ su3PoleDeformBase) su3PoleDeformOpen := by
  have hF : MapsTo su3PoleDeformBase su3PoleDeformOpen su3PoleOpen :=
    fun _ _ => su3StereoInv_mem_pole _
  exact (su3PoleSection_contDiffOn n).comp (su3PoleDeformBase_contDiffOn n) hF

theorem su3PoleDeformFiber_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (su3PoleFiberCoordinate ∘ (Prod.snd : ℝ × Mat3 → Mat3)) su3PoleDeformOpen := by
  have hP : MapsTo (Prod.snd : ℝ × Mat3 → Mat3) su3PoleDeformOpen (su3LastColumn ⁻¹' su3StereoOpen) :=
    fun _ h => h
  exact (su3PoleFiberCoordinate_contDiffOn n).comp contDiff_snd.contDiffOn hP

theorem su3PoleDeform_contDiffOn (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun tU : ℝ × Mat3 => su3PoleDeform tU.1 tU.2) su3PoleDeformOpen := by
  change ContDiffOn ℝ n
    (fun p : ℝ × Mat3 => (su3PoleSection ∘ su3PoleDeformBase) p *
      (su3PoleFiberCoordinate ∘ Prod.snd) p) su3PoleDeformOpen
  exact (su3PoleDeformSection_contDiffOn n).mul (su3PoleDeformFiber_contDiffOn n)

def su3TranslatedParameter (P : Mat3) (p : ℝ × Mat3) : ℝ × Mat3 :=
  (p.1,star P*p.2)

theorem su3TranslatedParameter_contDiff (n : WithTop ℕ∞) (P : Mat3) :
    ContDiff ℝ n (su3TranslatedParameter P) := by
  change ContDiff ℝ n (fun p : ℝ × Mat3 => (p.1,star P*p.2))
  have hM : ContDiff ℝ n (fun p : ℝ × Mat3 => star P*p.2) :=
    contDiff_const.mul contDiff_snd
  exact contDiff_fst.prodMk hM

theorem su3TranslatedPoleDeform_contDiffOn (n : WithTop ℕ∞) (P : Mat3) :
    ContDiffOn ℝ n (fun tU : ℝ × Mat3 => su3TranslatedPoleDeform P tU.1 tU.2)
      ((fun tU : ℝ × Mat3 => su3LastColumn (star P*tU.2)) ⁻¹' su3StereoOpen) := by
  let D := su3TranslatedParameter P ⁻¹' su3PoleDeformOpen
  have hM : MapsTo (su3TranslatedParameter P) D su3PoleDeformOpen := fun _ h => h
  have ht : ContDiffOn ℝ n
      ((fun tU : ℝ × Mat3 => su3PoleDeform tU.1 tU.2) ∘ su3TranslatedParameter P) D :=
    (su3PoleDeform_contDiffOn n).comp (su3TranslatedParameter_contDiff n P).contDiffOn hM
  change ContDiffOn ℝ n (fun p => P * (((fun tU : ℝ × Mat3 =>
    su3PoleDeform tU.1 tU.2) ∘ su3TranslatedParameter P) p)) D
  exact (contDiffOn_const : ContDiffOn ℝ n (fun _ : ℝ × Mat3 => P) D).mul ht

end SAQG.Foundation.WessZumino
