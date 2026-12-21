import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Original §9 lines 2827–2836. Exact exterior-cutoff step for the
first-jet order of pullback metric and mark linearizations. The first
jets can be read at the base point and its transformed axial image.
No division by the cutoff, and no Nash–Moser claim. -/
noncomputable section
set_option autoImplicit false
open Filter Set Metric
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialExterior

abbrev Lateral := EuclideanSpace ℝ (Fin 3)
abbrev LiftedTube := Prod Lateral ℝ

def materialAngularDeck (p : LiftedTube) : LiftedTube := (p.1,p.2+2*Real.pi)
def materialLateralCutoff (b : ContDiffBump (0:Lateral)) (p : LiftedTube) : ℝ := b p.1

theorem material_lateral_cutoff_smooth (b : ContDiffBump (0:Lateral)) :
    ContDiff ℝ ∞ (materialLateralCutoff b) := b.contDiff.comp contDiff_fst

theorem material_lateral_cutoff_seam (b : ContDiffBump (0:Lateral)) (p : LiftedTube) :
    materialLateralCutoff b (materialAngularDeck p)=materialLateralCutoff b p := rfl

theorem material_lateral_cutoff_inner (b : ContDiffBump (0:Lateral)) (p : LiftedTube)
    (hp : ‖p.1‖≤b.rIn) : materialLateralCutoff b p=1 :=
  b.one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right] using hp)

theorem material_lateral_cutoff_support (b : ContDiffBump (0:Lateral)) (p : LiftedTube)
    (hp : materialLateralCutoff b p≠0) : ‖p.1‖<b.rOut := by
  change p.1∈Function.support b at hp
  rw [b.support_eq,Metric.mem_ball,dist_zero_right] at hp
  exact hp

theorem material_outer_cutoff_on_moved_site
    (χ η : ContDiffBump (0:Lateral)) (p q : LiftedTube)
    (hp : materialLateralCutoff χ p≠0) (hMove : ‖q.1-p.1‖≤η.rIn-χ.rOut) :
    materialLateralCutoff η =ᶠ[𝓝 q] (fun _=>1) := by
  have hpo := material_lateral_cutoff_support χ p hp
  have hqo : ‖q.1‖<η.rIn := by
    have ht : ‖q.1‖≤‖q.1-p.1‖+‖p.1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (q.1-p.1) p.1
    linarith only [ht,hpo,hMove]
  have hb : (η : Lateral→ℝ) =ᶠ[𝓝 q.1] (1:Lateral→ℝ) :=
    η.eventuallyEq_one_of_mem_ball (by simpa only [mem_ball,dist_zero_right] using hqo)
  exact continuous_fst.continuousAt.tendsto.eventually hb

section FirstJets
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type*} [Fintype ι]

/-- The native mark uses the identity site, the pulled-back metric also
uses the composed axial coordinate site. Both are actual first jets. -/
def materialSampledFirstJet
    (s : ι→LiftedTube→LiftedTube)
    (A : ι→LiftedTube→V→L[ℝ]W)
    (B : ι→LiftedTube→(LiftedTube→L[ℝ]V)→L[ℝ]W)
    (u : LiftedTube→V) (x : LiftedTube) : W :=
  ∑ i, (A i x (u (s i x))+B i x (fderiv ℝ u (s i x)))

def actualBlendedExteriorLinearization
    (χ : ContDiffBump (0:Lateral))
    (s : ι→LiftedTube→LiftedTube)
    (A : ι→LiftedTube→V→L[ℝ]W)
    (B : ι→LiftedTube→(LiftedTube→L[ℝ]V)→L[ℝ]W)
    (u : LiftedTube→V) (g : LiftedTube→W) (p : LiftedTube) : W :=
  materialLateralCutoff χ p • materialSampledFirstJet s A B u p+
    (1-materialLateralCutoff χ p) • g p

theorem actual_material_cutoff_preserves_sampled_jet
    (η : ContDiffBump (0:Lateral)) (s : ι→LiftedTube→LiftedTube)
    (A : ι→LiftedTube→V→L[ℝ]W)
    (B : ι→LiftedTube→(LiftedTube→L[ℝ]V)→L[ℝ]W)
    (u : LiftedTube→V) (p : LiftedTube)
    (hη : ∀ i, materialLateralCutoff η =ᶠ[𝓝 (s i p)] (fun _=>1)) :
    materialSampledFirstJet s A B (fun x=>materialLateralCutoff η x • u x) p =
      materialSampledFirstJet s A B u p := by
  unfold materialSampledFirstJet
  refine Finset.sum_congr rfl (fun i _=>?_ )
  have hj : (fun x=>materialLateralCutoff η x • u x) =ᶠ[𝓝 (s i p)] u :=
    (hη i).mono fun x hx=>by
      change materialLateralCutoff η x=1 at hx
      change materialLateralCutoff η x • u x=u x
      rw [hx,one_smul]
  rw [hj.self_of_nhds,hj.fderiv_eq]

theorem original_material_exterior_first_jet_right_inverse
    (χ η : ContDiffBump (0:Lateral))
    (s : ι→LiftedTube→LiftedTube)
    (A : ι→LiftedTube→V→L[ℝ]W)
    (B : ι→LiftedTube→(LiftedTube→L[ℝ]V)→L[ℝ]W)
    (h : LiftedTube→W) (u : LiftedTube→V)
    (hLocal : ∀ p, materialLateralCutoff χ p≠0 → materialSampledFirstJet s A B u p=h p)
    (hMove : ∀ p, materialLateralCutoff χ p≠0 →
      ∀ i, ‖(s i p).1-p.1‖≤η.rIn-χ.rOut) :
    actualBlendedExteriorLinearization χ s A B
      (fun x=>materialLateralCutoff η x • u x) h=h := by
  funext p
  unfold actualBlendedExteriorLinearization
  by_cases hp : materialLateralCutoff χ p=0
  · simp [hp]
  · rw [actual_material_cutoff_preserves_sampled_jet η s A B u p
      (fun i=>material_outer_cutoff_on_moved_site χ η p (s i p) hp (hMove p hp i)),
      hLocal p hp,←add_smul]
    rw [show materialLateralCutoff χ p+(1-materialLateralCutoff χ p)=1 by ring,one_smul]

def materialExteriorLinearLift (η : ContDiffBump (0:Lateral))
    (R : (LiftedTube→W)→ₗ[ℝ](LiftedTube→V)) :
    (LiftedTube→W)→ₗ[ℝ] (LiftedTube→V) × (LiftedTube→W) where
  toFun h := (fun x=>materialLateralCutoff η x • R h x,h)
  map_add' h k := by
    ext x
    · simp [map_add,smul_add]
    · rfl
  map_smul' c h := by
    ext x
    · change materialLateralCutoff η x • R (c • h) x = c • (materialLateralCutoff η x • R h x)
      rw [map_smul,Pi.smul_apply]
      exact smul_comm (materialLateralCutoff η x) c (R h x)
    · rfl

theorem original_material_exterior_linear_lift
    (χ η : ContDiffBump (0:Lateral))
    (s : ι→LiftedTube→LiftedTube)
    (A : ι→LiftedTube→V→L[ℝ]W)
    (B : ι→LiftedTube→(LiftedTube→L[ℝ]V)→L[ℝ]W)
    (R : (LiftedTube→W)→ₗ[ℝ](LiftedTube→V)) (h : LiftedTube→W)
    (hLocal : ∀ p, materialLateralCutoff χ p≠0 → materialSampledFirstJet s A B (R h) p=h p)
    (hMove : ∀ p, materialLateralCutoff χ p≠0 →
      ∀ i, ‖(s i p).1-p.1‖≤η.rIn-χ.rOut) :
    actualBlendedExteriorLinearization χ s A B
      (materialExteriorLinearLift η R h).1 (materialExteriorLinearLift η R h).2=h :=
  original_material_exterior_first_jet_right_inverse χ η s A B h (R h) hLocal hMove

end FirstJets

#print axioms material_lateral_cutoff_smooth
#print axioms material_lateral_cutoff_seam
#print axioms material_outer_cutoff_on_moved_site
#print axioms original_material_exterior_first_jet_right_inverse
#print axioms original_material_exterior_linear_lift
end SAQG.Sections.Gravity.MaterialExterior
