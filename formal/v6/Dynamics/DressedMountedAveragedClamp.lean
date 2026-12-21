import Dynamics.DressedMountedVacuumPairing
import Dynamics.DressedMountedClampedPair
import Dynamics.DressedGraphRecoil

/-! Full finite original oscillator average in the held subtraction.
Actual D₂ uses the true squared signed contact on the ground; all
resolved first-order records come from that same mounted graph. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => ι×Copy
local notation "K" => κ×M
local notation "N" => ActualBoundedMountNumber (OctetMountIndex ι)

theorem original_mount_vacuum_parseval_as_finite_graph
    (F : State (OctetMountIndex ι))
    (h : ∀ n, 2<quanta n → F n=0) :
    (∑ n ∈ F.support, ‖F n‖^2)=∑ p : N, ‖F (actualMountBoundedOccupation p)‖^2 := by
  symm
  apply Finset.sum_bij_ne_zero (fun p _ _ => actualMountBoundedOccupation p)
  · intro p _ hp
    apply Finsupp.mem_support_iff.mpr
    intro hp0
    exact hp (by simp [hp0])
  · intro a _ _ b _ _ hab
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrFun hab i
  · intro n hn _
    have hn' : quanta n≤2 := by
      by_contra! ht
      exact (Finsupp.mem_support_iff.mp hn) (h n ht)
    obtain ⟨p,hp,_⟩ := actual_mount_number_bound_is_exhaustive n hn'
    refine ⟨p,Finset.mem_univ p,?_,hp⟩
    intro hz
    have hf : ‖F n‖=0 := by
      rw [hp] at hz
      exact sq_eq_zero_iff.mp hz
    exact (Finsupp.mem_support_iff.mp hn) (norm_eq_zero.mp hf)
  · intro p _ _
    rfl

def actualAveragedMountScalarD2 (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) : ℝ :=
  let C := actualMountContactInSignedFrame S x a b (varianceScale I Ω)
  ∑ t : κ, ∑ i : M, ∑ j : M,
    (C i j (C j i vacuum) (0:Occupation (OctetMountIndex ι))).re /
      actualMountMatterEnergy S x a b (k t) i

theorem original_averaged_mounted_scalar_dirac_clamp
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) :
    let E := fun t => actualMountMatterEnergy S x a b (k t)
    actualAveragedMountScalarD2 S x a b I Ω k =
      2*(∑ t : κ, ∑ i : M, ∑ j : M, ∑ p : N,
        (‖actualDiracPairSidebandState S x a b I Ω k ord t i j (actualMountBoundedOccupation p)‖^2+
         ‖actualScalarPairSidebandState S x a b I Ω k t i j (actualMountBoundedOccupation p)‖^2)/
           (E t i+E t j)) := by
  intro E
  let C := actualMountContactInSignedFrame S x a b (varianceScale I Ω)
  let W := fun (i j : M) (p : N) => ‖C i j vacuum (actualMountBoundedOccupation p)‖^2
  have hW (i j : M) (p : N) : W i j p=W j i p := by
    unfold W
    rw [show C i j vacuum=C j i vacuum from
      actual_signed_mount_contact_vacuum_is_symmetric S x a b (varianceScale I Ω) i j]
  have hP (i j : M) :
      (C i j (C j i vacuum) (0:Occupation (OctetMountIndex ι))).re=∑ p : N, W i j p := by
    have h := congrArg Complex.re
      (actual_signed_mount_vacuum_graph_parseval S x a b (varianceScale I Ω) i j)
    simp only [Complex.ofReal_re] at h
    rw [h]
    exact original_mount_vacuum_parseval_as_finite_graph (C i j vacuum) (fun n hn =>
      actual_signed_frame_contact_has_no_higher_ground_sideband S x a b I Ω i j n hn)
  have hTerms (t : κ) (i j : M) (p : N) :
      2*((‖actualDiracPairSidebandState S x a b I Ω k ord t i j (actualMountBoundedOccupation p)‖^2+
        ‖actualScalarPairSidebandState S x a b I Ω k t i j (actualMountBoundedOccupation p)‖^2)/
          (E t i+E t j))=((E t i)⁻¹*W i j p+(E t j)⁻¹*W j i p)/2 := by
    have h := original_mounted_clamp_at_actual_number_state S x a b I Ω k ord t i j
      (actualMountBoundedOccupation p)
    rw [←hW i j p]
    convert h using 1 <;> ring
  have hSym (t : κ) :
      (∑ i : M, ∑ j : M, ∑ p : N, ((E t i)⁻¹*W i j p+(E t j)⁻¹*W j i p)/2)
        = ∑ i : M, ∑ j : M, (∑ p : N, W i j p)/E t i := by
    simp only [add_div,Finset.sum_add_distrib,Finset.sum_div]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun i j : M => ∑ p : N, (E t j)⁻¹*W j i p/2)]
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro p _
    ring
  unfold actualAveragedMountScalarD2
  change (∑ t : κ, ∑ i : M, ∑ j : M,
    (C i j (C j i vacuum) (0:Occupation (OctetMountIndex ι))).re/E t i)=_
  simp_rw [hP,Finset.mul_sum,hTerms,hSym]

#print axioms original_mount_vacuum_parseval_as_finite_graph
#print axioms original_averaged_mounted_scalar_dirac_clamp
end SAQG.Full.Dynamics
