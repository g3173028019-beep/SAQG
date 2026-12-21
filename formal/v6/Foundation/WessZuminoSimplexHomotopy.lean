import Foundation.WessZuminoSimplexExtension
import Foundation.WessZuminoSU3DeformationSmooth

/-! Actual globally smooth simplex representatives for the common
avoided-pole deformation, obtained from genuinely local smooth
SU(3) families by the verified simplex saturation. The same matrix
deformation is applied on every shared original trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

structure LocalWZSimplex3 where
  domain : Set Real4
  openDomain : IsOpen domain
  containsSimplex : su3Simplex3Weights ⊆ domain
  field : Real4 → Mat3
  smooth : ContDiffOn ℝ 2 field domain
  specialUnitary : ∀ x ∈ domain, field x ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ

def wzLocalAvoidedDomain (P : Mat3) (F : LocalWZSimplex3) : Set Real4 :=
  F.domain ∩ ((fun x => su3LastColumn (star P*F.field x)) ⁻¹' su3StereoOpen)

theorem wzLocalAvoidedDomain_open (P : Mat3) (F : LocalWZSimplex3) :
    IsOpen (wzLocalAvoidedDomain P F) := by
  have hM : ContDiffOn ℝ 2 (fun x => star P * F.field x) F.domain :=
    contDiffOn_const.mul F.smooth
  have hV : ContDiffOn ℝ 2 (fun x => su3LastColumn (star P*F.field x)) F.domain :=
    su3LastColumnCLM.contDiff.comp_contDiffOn hM
  exact hV.continuousOn.isOpen_inter_preimage F.openDomain su3StereoOpen_isOpen

theorem wzLocalAvoidedDomain_contains (P : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (F : LocalWZSimplex3)
    (hPole : ∀ x ∈ su3Simplex3Weights, su3LastColumn (F.field x) ≠ su3LastColumn P) :
    su3Simplex3Weights ⊆ wzLocalAvoidedDomain P F := by
  intro x hx
  have hd := F.containsSimplex hx
  obtain ⟨hG,hp⟩ := su3Translate_to_pole_open P (F.field x) hP (F.specialUnitary x hd) (hPole x hx)
  exact ⟨hd,(su3Latitude_lt_one _ (su3LastColumn_unit _ hG) hp).ne⟩

def wzLocalAvoidedParam (F : LocalWZSimplex3) (p : ℝ × Real4) : ℝ × Mat3 :=
  (p.1,F.field p.2)

def wzLocalAvoidedPrism (P : Mat3) (F : LocalWZSimplex3) : Set (ℝ × Real4) :=
  (univ : Set ℝ) ×ˢ wzLocalAvoidedDomain P F

noncomputable def wzLocalAvoidedFlow (P : Mat3) (F : LocalWZSimplex3) (p : ℝ × Real4) : Mat3 :=
  su3TranslatedPoleDeform P p.1 (F.field p.2)

theorem wzLocalAvoidedParam_smooth (P : Mat3) (F : LocalWZSimplex3) :
    ContDiffOn ℝ 2 (wzLocalAvoidedParam F) (wzLocalAvoidedPrism P F) := by
  let D := wzLocalAvoidedPrism P F
  have hS : MapsTo (Prod.snd : ℝ × Real4 → Real4) D F.domain := fun _ h => h.2.1
  have hM : ContDiffOn ℝ 2 (F.field ∘ (Prod.snd : ℝ × Real4 → Real4)) D :=
    F.smooth.comp contDiff_snd.contDiffOn hS
  exact contDiff_fst.contDiffOn.prodMk hM

theorem wzLocalAvoidedFlow_smooth (P : Mat3) (F : LocalWZSimplex3) :
    ContDiffOn ℝ 2 (wzLocalAvoidedFlow P F) (wzLocalAvoidedPrism P F) := by
  let T := ((fun tU : ℝ × Mat3 => su3LastColumn (star P*tU.2)) ⁻¹' su3StereoOpen)
  have hT : MapsTo (wzLocalAvoidedParam F) (wzLocalAvoidedPrism P F) T :=
    fun _ h => h.2.2
  change ContDiffOn ℝ 2 ((fun tU : ℝ × Mat3 => su3TranslatedPoleDeform P tU.1 tU.2) ∘
    wzLocalAvoidedParam F) (wzLocalAvoidedPrism P F)
  exact ContDiffOn.comp (s := wzLocalAvoidedPrism P F) (t := T)
    (g := fun tU : ℝ × Mat3 => su3TranslatedPoleDeform P tU.1 tU.2)
    (f := wzLocalAvoidedParam F) (su3TranslatedPoleDeform_contDiffOn 2 P)
    (wzLocalAvoidedParam_smooth P F) hT

theorem wzLocalAvoidedFlow_specialUnitary (P : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (F : LocalWZSimplex3)
    (p : ℝ × Real4) (hp : p ∈ wzLocalAvoidedPrism P F) :
    wzLocalAvoidedFlow P F p ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  let Qp : Matrix.specialUnitaryGroup (Fin 3) ℂ := ⟨P,hP⟩
  have hM := F.specialUnitary p.2 hp.2.1
  have ht : star P * F.field p.2 ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
    mul_mem (star Qp).property hM
  have hx : su3LastColumn (star P * F.field p.2) ∈ su3PoleOpen :=
    su3StereoOpen_in_pole _ hp.2.2
  exact mul_mem hP (su3PoleDeform_specialUnitary p.1 _ ht hx)

theorem wzLocalAvoidedSimplex_has_global_representative (P : Mat3)
    (hP : P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) (F : LocalWZSimplex3)
    (hPole : ∀ x ∈ su3Simplex3Weights, su3LastColumn (F.field x) ≠ su3LastColumn P) :
    ∃ U : SmoothSU3 (ℝ × Real4),
      EqOn U.field (fun p => su3TranslatedPoleDeform P p.1 (F.field p.2))
        ((univ : Set ℝ) ×ˢ su3Simplex3Weights) :=
  wzLocalSimplexHomotopy_extend (wzLocalAvoidedDomain P F) (wzLocalAvoidedDomain_open P F)
    (wzLocalAvoidedDomain_contains P hP F hPole) (wzLocalAvoidedFlow P F)
    (wzLocalAvoidedFlow_smooth P F) (wzLocalAvoidedFlow_specialUnitary P hP F)

theorem wzLocalSimplexFamily_common_global_representatives {ι : Type*} [Fintype ι]
    (F : ι → LocalWZSimplex3) :
    ∃ P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
      ∃ U : ι → SmoothSU3 (ℝ × Real4),
        (∀ i x, x ∈ su3Simplex3Weights → su3LastColumn ((F i).field x) ≠ su3LastColumn P) ∧
        (∀ i, EqOn (U i).field (fun p => su3TranslatedPoleDeform P p.1 ((F i).field p.2))
          ((univ : Set ℝ) ×ˢ su3Simplex3Weights)) := by
  have hd (i : ι) : DifferentiableOn ℝ (F i).field su3Simplex3Weights :=
    ((F i).smooth.differentiableOn (by decide)).mono (F i).containsSimplex
  obtain ⟨v,hv,_,havoid⟩ := su3Simplex3_family_avoids_pole (fun i => (F i).field) hd
  obtain ⟨P,hP,hcol⟩ := su3LastColumn_surjective_unit v hv
  have hPole (i : ι) (x : Real4) (hx : x ∈ su3Simplex3Weights) :
      su3LastColumn ((F i).field x) ≠ su3LastColumn P := by
    obtain ⟨s,rfl⟩ := hx
    rw [hcol]
    exact havoid i s
  choose U hU using fun i => wzLocalAvoidedSimplex_has_global_representative P hP (F i) (hPole i)
  exact ⟨P,hP,U,hPole,hU⟩

end SAQG.Foundation.WessZumino
