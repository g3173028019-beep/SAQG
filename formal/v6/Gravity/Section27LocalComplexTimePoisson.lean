import Gravity.Section27LocalTimePoissonParticular
import Gravity.Section27SquareLaplacian

/-! The already verified real coordinate inverse, transported to the
complex branch coordinate. Its Euclidean operator is exactly the usual
real Laplacian on ℂ: the axes are 1 and I, with no norm scale factor. -/
namespace SAQG.Full.Gravity.ProductScreen
open Set Metric Complex InnerProductSpace Laplacian
open SAQG.Gravity.Section27Fourier
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 600000

def branchPlaneCoords : ℂ ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

private theorem branchPlaneCoords_one : branchPlaneCoords 1=axisVector 0 := by
  funext i
  fin_cases i <;> simp [branchPlaneCoords,axisVector,ContinuousLinearEquiv.finTwoArrow_symm_apply]

private theorem branchPlaneCoords_I : branchPlaneCoords Complex.I=axisVector 1 := by
  funext i
  fin_cases i <;> simp [branchPlaneCoords,axisVector,ContinuousLinearEquiv.finTwoArrow_symm_apply]

theorem actual_branch_complex_laplacian_eq_euclidean (f : Plane→ℝ) (H : ContDiff ℝ 2 f)
    (z : ℂ) :
    Δ (fun y=>f (branchPlaneCoords y)) z=euclideanLap f (branchPlaneCoords z) := by
  let C : ℂ →L[ℝ] Plane := branchPlaneCoords.toContinuousLinearMap
  have A := C.iteratedFDeriv_comp_right (i:=2) H z (by norm_num)
  have C₁ : (fun i : Fin 2=>C (![1,1] i))=(fun _ : Fin 2=>axisVector 0) := by
    funext i
    fin_cases i <;> exact branchPlaneCoords_one
  have C₂ : (fun i : Fin 2=>C (![Complex.I,Complex.I] i))=(fun _ : Fin 2=>axisVector 1) := by
    funext i
    fin_cases i <;> exact branchPlaneCoords_I
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 (f ∘ C) z ![1,1] +
    iteratedFDeriv ℝ 2 (f ∘ C) z ![Complex.I,Complex.I] = _
  rw [A]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,C₁,C₂]
  let A := iteratedFDeriv ℝ 2 f (C z)
  change A (fun _=>axisVector 0) + A (fun _=>axisVector 1) =
    ((1:ℝ)^2)⁻¹ • directionalEval 0 A + ((1:ℝ)^2)⁻¹ • directionalEval 1 A
  simp only [one_pow,inv_one,one_smul,directionalEval_apply]

/-- For all times in one genuine open interval, the ordinary complex
coordinate Laplacian has a single joint real particular on a fixed disk.
The true source is only assumed jointly smooth on the originally given disk. -/
theorem actual_local_time_complex_poisson_particular (q : (ℝ × ℂ) → ℝ)
    (I : Set ℝ) (IO : IsOpen I) {S : ℝ} (S0 : 0<S)
    (Q : ContDiffOn ℝ ∞ q (I ×ˢ ball (0:ℂ) S)) :
    ∃ σ : ℝ, 0<σ ∧ σ≤S ∧ ∃ p : (ℝ × ℂ) → ℝ,
      ContDiffOn ℝ ∞ p (I ×ˢ (univ : Set ℂ)) ∧
      ∀ t∈I, ContDiff ℝ ∞ (fun z=>p (t,z)) ∧
        ∀ z∈ball (0:ℂ) σ, Δ (fun w=>p (t,w)) z=q (t,z) := by
  let C := branchPlaneCoords
  let O : Set Plane := C.symm ⁻¹' ball (0:ℂ) S
  have OO : IsOpen O := isOpen_ball.preimage C.symm.continuous
  have O₀ : (0:Plane)∈O := by
    change C.symm 0∈ball (0:ℂ) S
    simpa only [map_zero] using mem_ball_self S0
  let A := fun p : SpaceTime=>(p.1,C.symm p.2)
  let q₀ := fun p : SpaceTime=>q (A p)
  have SA : ContDiff ℝ ∞ A := contDiff_fst.prodMk (C.symm.contDiff.comp contDiff_snd)
  have MA : MapsTo A (I ×ˢ O) (I ×ˢ ball (0:ℂ) S) := fun _ z=>⟨z.1,z.2⟩
  have SQ : ContDiffOn ℝ ∞ q₀ (I ×ˢ O) := Q.comp SA.contDiffOn MA
  obtain ⟨ρ,ρ0,RO,U,HU,HV⟩ :=
    actual_local_time_euclidean_poisson_particular q₀ I IO O OO 0 O₀ SQ
  let W : Set ℂ := C ⁻¹' ball (0:Plane) ρ
  have WO : IsOpen W := isOpen_ball.preimage C.continuous
  have W₀ : (0:ℂ)∈W := by
    change C 0∈ball (0:Plane) ρ
    simpa only [map_zero] using mem_ball_self ρ0
  obtain ⟨s,s0,M⟩ := Metric.isOpen_iff.1 WO 0 W₀
  let σ := min s S
  have m : ball (0:ℂ) σ ⊆ W := (ball_subset_ball (min_le_left _ _)).trans M
  let B := fun p : ℝ × ℂ =>(p.1,C p.2)
  let p := fun z : ℝ × ℂ =>U (B z)
  have BS : ContDiff ℝ ∞ B := contDiff_fst.prodMk (C.contDiff.comp contDiff_snd)
  have BM : MapsTo B (I ×ˢ (univ : Set ℂ)) (I ×ˢ (univ : Set Plane)) := fun _ a=>⟨a.1,mem_univ _⟩
  refine ⟨σ,lt_min s0 S0,min_le_right _ _,p,HU.comp BS.contDiffOn BM,?_⟩
  intro t T
  obtain ⟨D,E⟩ := HV t T
  refine ⟨D.comp C.contDiff,?_⟩
  intro z Z
  have P : C z∈ball (0:Plane) ρ := m Z
  change Δ (fun y=>U (t,C y)) z=q (t,z)
  rw [actual_branch_complex_laplacian_eq_euclidean (fun y=>U (t,y)) (D.of_le (by simp)) z]
  have J := E P
  change euclideanLap (fun y=>U (t,y)) (C z)=q (t,C.symm (C z)) at J
  rw [C.symm_apply_apply] at J
  exact J

#print axioms actual_branch_complex_laplacian_eq_euclidean
#print axioms actual_local_time_complex_poisson_particular

end
end SAQG.Full.Gravity.ProductScreen
