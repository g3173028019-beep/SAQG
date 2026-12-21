import Foundation.EndpointComplexAlignmentEnergy
import Foundation.FibreHilbert

/-! Actual zero-boundary energy-domain completion on the cutoff disk.
The graph is the closure of true smooth compact-inside coordinate jets
in L²⊕L²²; the sharp comparison passes to its entire energy domain. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
namespace SAQG.Foundation.EndpointDirichletGraph
open Set MeasureTheory Filter
open EndpointDiskAlignment EndpointBesselFirstRoot EndpointComplexAlignmentEnergy
noncomputable section

abbrev DiskVolume (R : ℝ) : Measure (ℝ×ℝ) := volume.restrict (actualDisk R)
abbrev DiskL2 (R : ℝ) := Lp ℂ 2 (DiskVolume R)
abbrev DirichletJet (R : ℝ) := DiskL2 R × (DiskL2 R × DiskL2 R)

theorem disk_continuous_memLp {R : ℝ} (hR : 0≤R) {f : ℝ×ℝ→ℂ} (hf : Continuous f) :
    MemLp f 2 (DiskVolume R) :=
  (memLp_two_iff_integrable_sq_norm hf.measurable.aestronglyMeasurable).2
    ((hf.norm.pow 2).continuousOn.integrableOn_compact (actualDisk_compact hR))

def diskL2OfContinuous {R : ℝ} (hR : 0≤R) {f : ℝ×ℝ→ℂ} (hf : Continuous f) : DiskL2 R :=
  (disk_continuous_memLp hR hf).toLp f

theorem diskL2OfContinuous_sq {R : ℝ} (hR : 0≤R) {f : ℝ×ℝ→ℂ} (hf : Continuous f) :
    ‖diskL2OfContinuous hR hf‖^2=∫ p in actualDisk R,‖f p‖^2 := by
  rw [FibreHilbert.lp_norm_sq]
  apply integral_congr_ae
  filter_upwards [(disk_continuous_memLp hR hf).coeFn_toLp] with p hp
  change (diskL2OfContinuous hR hf) p = f p at hp
  rw [hp]

theorem disk_derivative_continuous {f : ℝ×ℝ→ℂ} (hf : ContDiff ℝ 1 f) (axis : Bool) :
    Continuous (fun p=>fderiv ℝ f p (endpointAxis axis)) := by
  have C : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
  have H : Continuous ((ContinuousLinearMap.apply ℝ ℂ (endpointAxis axis)) ∘ fderiv ℝ f) :=
    (ContinuousLinearMap.apply ℝ ℂ (endpointAxis axis)).continuous.comp C
  exact H

def actualSmoothDirichletJet {R : ℝ} (hR : 0≤R) {f : ℝ×ℝ→ℂ} (F : ContDiff ℝ 1 f) :
    DirichletJet R :=
  (diskL2OfContinuous hR F.continuous,
   diskL2OfContinuous hR (disk_derivative_continuous F true),
   diskL2OfContinuous hR (disk_derivative_continuous F false))

def diskDirichletCore (R : ℝ) (hR : 0≤R) : Set (DirichletJet R) :=
  {Z | ∃ (f : ℝ×ℝ→ℂ) (F : ContDiff ℝ ⊤ f) (b : ℝ),
      0≤b ∧ b<R ∧ (∀ p : ℝ×ℝ,b^2≤p.1^2+p.2^2 → f p=0) ∧
      Z=actualSmoothDirichletJet hR (F.of_le (by simp))}

def actualDiskDirichlet (R : ℝ) (hR : 0≤R) : Set (DirichletJet R) :=
  closure (diskDirichletCore R hR)

def cartesianGraphEnergy {R : ℝ} (Z : DirichletJet R) : ℝ :=
  ‖Z.2.1‖^2+‖Z.2.2‖^2

def actualDirichletAlignmentCost {R : ℝ} (lamY θ : ℝ) (Z : DirichletJet R) : ℝ :=
  (lamY*θ^2/2)*cartesianGraphEnergy Z

theorem smoothDirichlet_graphEnergy {R : ℝ} (hR : 0≤R) {f : ℝ×ℝ→ℂ} (F : ContDiff ℝ 1 f) :
    cartesianGraphEnergy (actualSmoothDirichletJet hR F)=
      ∫ p in actualDisk R,diskComplexKinetic f p := by
  unfold cartesianGraphEnergy actualSmoothDirichletJet
  dsimp only
  rw [diskL2OfContinuous_sq,diskL2OfContinuous_sq]
  unfold diskComplexKinetic
  have I (axis : Bool) : IntegrableOn (fun p=>‖fderiv ℝ f p (endpointAxis axis)‖^2)
      (actualDisk R) :=
    (((disk_derivative_continuous F axis).norm.pow 2).continuousOn.integrableOn_compact (actualDisk_compact hR))
  exact (integral_add (I true) (I false)).symm

theorem smoothDirichlet_mass {R : ℝ} (hR : 0≤R) {f : ℝ×ℝ→ℂ} (F : ContDiff ℝ 1 f) :
    ‖(actualSmoothDirichletJet hR F).1‖^2=∫ p in actualDisk R,‖f p‖^2 :=
  diskL2OfContinuous_sq hR F.continuous

theorem actual_dirichlet_graph_rayleigh (R j : ℝ) (hR : 0<R)
    (hj : 0<j) (Hj : ∀ x : ℝ, 0<x → x<j → 0<Jzero x)
    (Z : DirichletJet R) (H : Z∈actualDiskDirichlet R hR.le) :
    (j/R)^2*‖Z.1‖^2≤cartesianGraphEnergy Z := by
  let Good := {z : DirichletJet R | (j/R)^2*‖z.1‖^2≤cartesianGraphEnergy z}
  have CC : Continuous (@cartesianGraphEnergy R) :=
    ((continuous_fst.comp continuous_snd).norm.pow 2).add
      ((continuous_snd.comp continuous_snd).norm.pow 2)
  have CG : IsClosed Good := isClosed_le (continuous_const.mul (continuous_fst.norm.pow 2)) CC
  have C₀ : diskDirichletCore R hR.le⊆Good := by
    rintro _ ⟨f,F,b,hb,hbR,fb,rfl⟩
    change (j/R)^2*‖(actualSmoothDirichletJet hR.le (F.of_le (by simp))).1‖^2≤_
    rw [smoothDirichlet_mass,smoothDirichlet_graphEnergy]
    exact actual_complex_rayleigh_on_disk R b j hR hb hbR hj Hj f (F.of_le (by simp)) fb
  exact closure_minimal C₀ CG H

theorem original_completed_disk_alignment_cost (lamY θ R : ℝ) (hLam : 0≤lamY) (hR : 0<R)
    (Z : DirichletJet R) (H : Z∈actualDiskDirichlet R hR.le) (unit : ‖Z.1‖=1) :
    ∃ j : ℝ, 0<j ∧ Complex.besselJ 0 (j:ℂ)=0 ∧ (∀ x : ℝ, 0<x → x<j → 0<Jzero x) ∧
      lamY*θ^2*j^2/(2*R^2)≤actualDirichletAlignmentCost lamY θ Z := by
  obtain ⟨j,hj,hJ,HJ⟩ := actual_BesselJ0_first_positive_zero
  refine ⟨j,hj,hJ,HJ,?_⟩
  have q := actual_dirichlet_graph_rayleigh R j hR hj HJ Z H
  rw [unit,one_pow,mul_one] at q
  unfold actualDirichletAlignmentCost
  convert mul_le_mul_of_nonneg_left q (show 0≤lamY*θ^2/2 by positivity) using 1
  field_simp [hR.ne']

#print axioms smoothDirichlet_graphEnergy
#print axioms actual_dirichlet_graph_rayleigh
#print axioms original_completed_disk_alignment_cost
end
end SAQG.Foundation.EndpointDirichletGraph
