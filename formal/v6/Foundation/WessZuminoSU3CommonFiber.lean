import Foundation.WessZuminoSU3Avoidance
import Foundation.WessZuminoSU3DeformationSmooth

/-! A single avoided pole and a single ambient smooth deformation
serve a whole finite family of actual 3-simplices. In particular a
common face remains common; this is the geometric input, separate
from integration, chain Stokes and the integer degree theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def su3TranslatedStereoDomain (P : Mat3) : Set (ℝ × Mat3) :=
  (fun tU : ℝ × Mat3 => su3LastColumn (star P*tU.2)) ⁻¹' su3StereoOpen

theorem su3Simplex3_common_fiber {ι : Type*} [Fintype ι]
    (F : ι → Real4 → Mat3)
    (hF : ∀ i, DifferentiableOn ℝ (F i) su3Simplex3Weights)
    (hU : ∀ i x, x ∈ su3Simplex3Weights → F i x ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    ∃ P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
      (∀ n : WithTop ℕ∞,
        ContDiffOn ℝ n (fun tU : ℝ × Mat3 => su3TranslatedPoleDeform P tU.1 tU.2)
          (su3TranslatedStereoDomain P)) ∧
      ∀ i (x : Convexity.StdSimplex ℝ (Fin 4)),
        let U := F i (fun j => x.weights j)
        (∀ t : ℝ, (t,U) ∈ su3TranslatedStereoDomain P ∧
          su3TranslatedPoleDeform P t U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) ∧
        su3TranslatedPoleDeform P 0 U = U ∧
        ∃ z w : ℂ, ‖z‖^2+‖w‖^2=1 ∧
          su3TranslatedPoleDeform P 1 U =
            (P * su3PoleSection (-su3North)) * embeddedSU2Block z w := by
  obtain ⟨v,hv,_,hPole⟩ := su3Simplex3_family_avoids_pole F hF
  obtain ⟨P,hP,hCol⟩ := su3LastColumn_surjective_unit v hv
  refine ⟨P,hP,fun n => su3TranslatedPoleDeform_contDiffOn n P,?_⟩
  intro i x
  let U := F i (fun j => x.weights j)
  have hU' : U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := hU i _ ⟨x,rfl⟩
  have hp : su3LastColumn U ≠ su3LastColumn P := by
    rw [hCol]
    exact hPole i x
  obtain ⟨hm,ho⟩ := su3Translate_to_pole_open P U hP hU' hp
  obtain ⟨hu,hz,hr⟩ := su3TranslatedPoleDeform_retract P U hP hU' hp
  refine ⟨fun t => ⟨?_,hu t⟩,hz,hr⟩
  change su3Latitude (su3LastColumn (star P*U)) ≠ 1
  exact (su3Latitude_lt_one _ (su3LastColumn_unit _ hm) ho).ne

theorem su3TranslatedPoleDeform_matched_face (P : Mat3) (F G : Real4 → Mat3)
    (i j : Fin 4) (s : Set Real3)
    (h : ∀ x ∈ s, F (Fin.insertNth i 0 x) = G (Fin.insertNth j 0 x)) :
    ∀ t x, x ∈ s →
      su3TranslatedPoleDeform P t (F (Fin.insertNth i 0 x)) =
        su3TranslatedPoleDeform P t (G (Fin.insertNth j 0 x)) := by
  intro t x hx
  rw [h x hx]

end SAQG.Foundation.WessZumino
