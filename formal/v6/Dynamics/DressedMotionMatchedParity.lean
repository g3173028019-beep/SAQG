import Dynamics.DressedSignedSpectrum

/-! §18.08, lines 5370–5375, signed scalar sector. Reflection of the load
transports every actual eigendirection, choosing its sign to preserve
the matching incident component. Thus the true matched amplitude is
even in this transported labeling. Arbitrary independently chosen
frames in multiple eigenspaces are not asserted to coincide. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Matrix SAQG.Quantum
open scoped Matrix
namespace SAQG.Full.Dynamics
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def dressedEigenvectorLoadReflection (μ : ℝ) (v : SignedBlockIndex ι→ℝ) :
    SignedBlockIndex ι→ℝ :=
  fun q => if (0<μ ↔ q.2=0) then v q else -v q

def actualScalarMatchedEigenAmplitude (S : SpectralPort ι) (μ : ℝ)
    (v : SignedBlockIndex ι→ℝ) (j : Fin 2) : ℝ :=
  if (0<μ ↔ j=0) then
    Real.sqrt (dressedFluxScale S |μ|) * (∑ i, S.column i*v (i,j))
  else 0

theorem actual_signed_eigenvectors_reflect_with_load (S : SpectralPort ι) (r μ : ℝ)
    (v : SignedBlockIndex ι→ℝ) (he : realSignedScalarBody S r *ᵥ v=μ • v) :
    realSignedScalarBody S (-r) *ᵥ dressedEigenvectorLoadReflection μ v =
      μ • dressedEigenvectorLoadReflection μ v := by
  let w := dressedEigenvectorLoadReflection μ v
  have hL (i : ι) : S.mass i*v (i,0)+r*S.column i*signedFirstRight S v=μ*v (i,0) :=
    (actual_signed_body_mulVec_left S r v i).symm.trans (congrFun he (i,0))
  have hR (i : ι) : r*S.column i*signedFirstLeft S v-S.mass i*v (i,1)=μ*v (i,1) :=
    (actual_signed_body_mulVec_right S r v i).symm.trans (congrFun he (i,1))
  change realSignedScalarBody S (-r) *ᵥ w=μ • w
  by_cases h : 0<μ
  · have hw₀ (i : ι) : w (i,0)=v (i,0) := by simp [w,dressedEigenvectorLoadReflection,h]
    have hw₁ (i : ι) : w (i,1)=-v (i,1) := by simp [w,dressedEigenvectorLoadReflection,h]
    have hleft : signedFirstLeft S w=signedFirstLeft S v := by simp only [signedFirstLeft,hw₀]
    have hright : signedFirstRight S w= -signedFirstRight S v := by
      simp only [signedFirstRight,hw₁,mul_neg,Finset.sum_neg_distrib]
    funext ⟨i,j⟩
    fin_cases j
    · change (realSignedScalarBody S (-r) *ᵥ w) (i,0)=μ*w (i,0)
      rw [actual_signed_body_mulVec_left,hw₀,hright]
      linear_combination hL i
    · change (realSignedScalarBody S (-r) *ᵥ w) (i,1)=μ*w (i,1)
      rw [actual_signed_body_mulVec_right,hw₁,hleft]
      linear_combination -(hR i)
  · have hw₀ (i : ι) : w (i,0)=-v (i,0) := by simp [w,dressedEigenvectorLoadReflection,h]
    have hw₁ (i : ι) : w (i,1)=v (i,1) := by simp [w,dressedEigenvectorLoadReflection,h]
    have hleft : signedFirstLeft S w= -signedFirstLeft S v := by
      simp only [signedFirstLeft,hw₀,mul_neg,Finset.sum_neg_distrib]
    have hright : signedFirstRight S w=signedFirstRight S v := by simp only [signedFirstRight,hw₁]
    funext ⟨i,j⟩
    fin_cases j
    · change (realSignedScalarBody S (-r) *ᵥ w) (i,0)=μ*w (i,0)
      rw [actual_signed_body_mulVec_left,hw₀,hright]
      linear_combination -(hL i)
    · change (realSignedScalarBody S (-r) *ᵥ w) (i,1)=μ*w (i,1)
      rw [actual_signed_body_mulVec_right,hw₁,hleft]
      linear_combination hR i

theorem dressed_load_reflection_involution (μ : ℝ) (v : SignedBlockIndex ι→ℝ) :
    dressedEigenvectorLoadReflection μ (dressedEigenvectorLoadReflection μ v)=v := by
  funext q
  by_cases h : 0<μ ↔ q.2=0 <;> simp [dressedEigenvectorLoadReflection,h]

theorem actual_matched_sign_frame_coefficient (S : SpectralPort ι) (r : ℝ)
    (k : SignedBlockIndex ι) (j : Fin 2) :
    ((dressedSignedEigenframe S r)ᵀ*actualDressedScalarPort S r) k j =
    actualScalarMatchedEigenAmplitude S (dressedSignedEigen S r k)
      (fun i => dressedSignedEigenframe S r i k) j := by
  rw [actual_dressed_scalar_frame_entries]
  unfold actualScalarMatchedEigenAmplitude
  have hI : ((dressedSignedEigenframe S r)ᵀ*dressedScalarIncident S) k j=
    ∑ i, S.column i*dressedSignedEigenframe S r (i,j) k := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.transpose_apply,dressedScalarIncident,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact mul_comm _ _
  rw [hI]

theorem actual_matched_eigen_amplitude_even_in_transported_label (S : SpectralPort ι)
    (μ : ℝ) (v : SignedBlockIndex ι→ℝ) (j : Fin 2) :
    actualScalarMatchedEigenAmplitude S μ (dressedEigenvectorLoadReflection μ v) j =
      actualScalarMatchedEigenAmplitude S μ v j := by
  by_cases h : (0<μ ↔ j=0) <;>
    simp [actualScalarMatchedEigenAmplitude,dressedEigenvectorLoadReflection,h]

#print axioms actual_signed_eigenvectors_reflect_with_load
#print axioms dressed_load_reflection_involution
#print axioms actual_matched_sign_frame_coefficient
#print axioms actual_matched_eigen_amplitude_even_in_transported_label
end SAQG.Full.Dynamics
