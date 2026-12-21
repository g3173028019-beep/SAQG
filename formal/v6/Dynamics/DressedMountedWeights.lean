import Dynamics.DressedResolventSpectrum

/-! The true positive and negative signed eigenspaces supply the two
diagonal dressed weights. Tripling or fitting channels is unnecessary:
the off-diagonal mounting read and both diagonal dressed reads are
linked coefficient by coefficient, even at repeated eigenvalues. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1750000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "N" => SignedBlockIndex ι

theorem dressed_eigenframe_is_actual_eigenvector (S : SpectralPort ι) (r : ℝ) (j : N) :
    let v := fun i => dressedSignedEigenframe S r i j
    realSignedScalarBody S r *ᵥ v = (dressedSignedEigen S r j) • v := by
  intro v
  change realSignedScalarBody S r *ᵥ (fun i => dressedSignedEigenframe S r i j)=_
  simpa [v,dressedSignedEigen,dressedSignedEigenframe] using
    (actual_real_signed_body_is_hermitian S r).mulVec_eigenvectorBasis j

theorem dressed_positive_incident_coordinates (S : SpectralPort ι) (r : ℝ) (j : N)
    (hμ : 0<dressedSignedEigen S r j) :
    dressedIncidentInEigenframe S r j 1 =
      r*dressedPhi S (dressedSignedEigen S r j)*dressedIncidentInEigenframe S r j 0 := by
  let v := fun i => dressedSignedEigenframe S r i j
  let μ := dressedSignedEigen S r j
  have hv : realSignedScalarBody S r *ᵥ v = μ • v :=
    dressed_eigenframe_is_actual_eigenvector S r j
  rw [dressedIncidentInEigenframe_exact S r j 1,dressedIncidentInEigenframe_exact S r j 0]
  change (∑ i,S.column i*v (i,1)) = r*dressedPhi S μ*signedFirstLeft S v
  simp only [dressedPhi,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_dressed_positive_eigenvector_lower_row S r μ hμ v hv]
  unfold SpectralPort.p
  ring

theorem dressed_negative_incident_coordinates (S : SpectralPort ι) (r : ℝ) (j : N)
    (hμ : dressedSignedEigen S r j<0) :
    dressedIncidentInEigenframe S r j 0 =
      -r*dressedPhi S (-dressedSignedEigen S r j)*dressedIncidentInEigenframe S r j 1 := by
  let v := fun i => dressedSignedEigenframe S r i j
  let μ := dressedSignedEigen S r j
  have hv : realSignedScalarBody S r *ᵥ v = μ • v :=
    dressed_eigenframe_is_actual_eigenvector S r j
  have hUpper (i : ι) : v (i,0)=(-r)*S.column i*signedFirstRight S v/(S.mass i+(-μ)) := by
    have H := congrFun hv (i,(0:Fin 2))
    change (realSignedScalarBody S r *ᵥ v) (i,0)=μ*v (i,0) at H
    rw [actual_signed_body_mulVec_left] at H
    apply (eq_div_iff (add_pos (S.positive i) (neg_pos.mpr hμ)).ne').2
    linear_combination H
  rw [dressedIncidentInEigenframe_exact S r j 0,dressedIncidentInEigenframe_exact S r j 1]
  change (∑ i,S.column i*v (i,0)) = -r*dressedPhi S (-μ)*signedFirstRight S v
  simp only [dressedPhi,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hUpper]
  unfold SpectralPort.p
  ring

theorem dressed_signed_spec_paired_read
    {ν : Type*} [Fintype ν]
    (S : SpectralPort ι) (r : ℝ) (F : Matrix N ν ℝ) (f : ℝ→ℝ) (a b : ν) :
    let W := (dressedSignedEigenframe S r)ᵀ*F
    (Fᵀ*dressedSignedSpec S r f*F) a b =
      ∑ i, W i a*f (dressedSignedEigen S r i)*W i b := by
  intro W
  let U := dressedSignedEigenframe S r
  let D := diagonal (fun i => f (dressedSignedEigen S r i))
  have he : Fᵀ*(U*D*Uᵀ)*F=Wᵀ*D*W := by
    simp only [W,U,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  change (Fᵀ*(U*D*Uᵀ)*F) a b=_
  rw [he,Matrix.mul_apply]
  simp only [D,Matrix.mul_diagonal,Matrix.transpose_apply]

theorem actual_dressed_signed_port_diag (S : SpectralPort ι) (r : ℝ)
    (f : ℝ→ℝ) (j : Fin 2) :
    let E0 := dressedIncidentInEigenframe S r
    let V := actualDressedScalarPort S r
    (Vᵀ*dressedSignedSpec S r f*V) j j =
      ∑ i, if (0<dressedSignedEigen S r i ↔ j=0) then
        dressedFluxScale S |dressedSignedEigen S r i| *
          f (dressedSignedEigen S r i)*(E0 i j)^2
      else 0 := by
  intro E0 V
  rw [dressed_signed_spec_paired_read]
  apply Finset.sum_congr rfl
  intro i _
  have hφ : 0<dressedFluxScale S |dressedSignedEigen S r i| :=
    dressedFluxScale_positive S (abs_pos.2 (actual_real_signed_body_eigen_ne S r i))
  have he : ((dressedSignedEigenframe S r)ᵀ*V) i j =
      if (0<dressedSignedEigen S r i ↔ j=0) then
        Real.sqrt (dressedFluxScale S |dressedSignedEigen S r i|)*E0 i j else 0 :=
    actual_dressed_scalar_frame_entries S r i j
  rw [he]
  split_ifs with h
  · have hs : Real.sqrt (dressedFluxScale S |dressedSignedEigen S r i|)^2=
        dressedFluxScale S |dressedSignedEigen S r i| := Real.sq_sqrt hφ.le
    linear_combination f (dressedSignedEigen S r i)*(E0 i j)^2*hs
  · ring

theorem actual_dressed_signed_port_offdiag_zero (S : SpectralPort ι) (r : ℝ)
    (f : ℝ→ℝ) (a b : Fin 2) (hab : a≠b) :
    let V := actualDressedScalarPort S r
    (Vᵀ*dressedSignedSpec S r f*V) a b=0 := by
  intro V
  rw [dressed_signed_spec_paired_read]
  apply Finset.sum_eq_zero
  intro i _
  have ha := actual_dressed_scalar_frame_entries S r i a
  have hb := actual_dressed_scalar_frame_entries S r i b
  dsimp only at ha hb
  change ((dressedSignedEigenframe S r)ᵀ*actualDressedScalarPort S r) i a *_
    *((dressedSignedEigenframe S r)ᵀ*actualDressedScalarPort S r) i b=_
  rw [ha,hb]
  by_cases h : 0<dressedSignedEigen S r i <;> fin_cases a <;> fin_cases b <;> simp_all

theorem actual_loaded_signed_cross_sums_both_dressed_reads (S : SpectralPort ι)
    (r : ℝ) (f : ℝ→ℝ) :
    let E := dressedScalarIncident S
    let V := actualDressedScalarPort S r
    2*(Eᵀ*dressedSignedSpec S r (fun t => t*f t)*E) 0 1 =
      r*((Vᵀ*dressedSignedSpec S r f*V) 0 0+(Vᵀ*dressedSignedSpec S r f*V) 1 1) := by
  intro E V
  rw [dressed_signed_spec_paired_read]
  have h0 := actual_dressed_signed_port_diag S r f 0
  have h1 := actual_dressed_signed_port_diag S r f 1
  try dsimp only at h0 h1
  rw [mul_add]
  change _=r*((actualDressedScalarPort S r)ᵀ*dressedSignedSpec S r f*
    actualDressedScalarPort S r) 0 0+r*((actualDressedScalarPort S r)ᵀ*dressedSignedSpec S r f*
    actualDressedScalarPort S r) 1 1
  rw [h0,h1]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let t := dressedSignedEigen S r i
  let X := dressedIncidentInEigenframe S r i 0
  let Y := dressedIncidentInEigenframe S r i 1
  change 2*(X*(t*f t)*Y)=r*(if (0<t↔True) then dressedFluxScale S |t| *f t*X^2 else 0)+
    r*(if (0<t↔(1:Fin 2)=0) then dressedFluxScale S |t| *f t*Y^2 else 0)
  by_cases ht : 0<t
  · have hY : Y=r*dressedPhi S t*X := dressed_positive_incident_coordinates S r i ht
    rw [hY]
    simp [ht,abs_of_pos ht,dressedFluxScale] <;> ring
  · have hn : t≠0 := actual_real_signed_body_eigen_ne S r i
    have hneg : t<0 := lt_of_le_of_ne (le_of_not_gt ht) hn
    have hX : X=-r*dressedPhi S (-t)*Y := dressed_negative_incident_coordinates S r i hneg
    rw [hX]
    simp [ht,abs_of_nonpos hneg.le,dressedFluxScale] <;> ring

#print axioms dressed_positive_incident_coordinates
#print axioms dressed_negative_incident_coordinates
#print axioms actual_dressed_signed_port_offdiag_zero
#print axioms actual_loaded_signed_cross_sums_both_dressed_reads
end SAQG.Full.Dynamics
