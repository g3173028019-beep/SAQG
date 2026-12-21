import Dynamics.DressedScalarBody
import Dynamics.DressedLoadedGram
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Direct Feynman–Hellmann identity of the original loaded signed block.
The hypothesis is a differentiable local normalized eigenbranch, not an
assertion of such a branch across every pole degeneracy. The separate
spectral-projector argument does not depend on this hypothesis. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum Filter
set_option maxHeartbeats 1550000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def signedLoadSlope (S : SpectralPort ι) :
    Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ :=
  fun i j => if i.2=j.2 then 0 else S.column i.1*S.column j.1

theorem actual_signed_body_entry_hasDerivAt (S : SpectralPort ι) (r : ℝ)
    (i j : SignedBlockIndex ι) :
    HasDerivAt (fun t => realSignedScalarBody S t i j) (signedLoadSlope S i j) r := by
  by_cases h : i.2=j.2
  · simp only [realSignedScalarBody,signedLoadSlope,h,ite_true]
    exact hasDerivAt_const _ _
  · simpa [realSignedScalarBody,signedLoadSlope,h,mul_assoc] using
      (hasDerivAt_id r).mul_const (S.column i.1*S.column j.1)

private theorem signed_load_slope_left (S : SpectralPort ι)
    (v : SignedBlockIndex ι→ℝ) (i : ι) :
    (signedLoadSlope S *ᵥ v) (i,0)=S.column i*signedFirstRight S v := by
  rw [signedFirstRight,Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  simp only [Fin.sum_univ_two,Matrix.row_apply,signedLoadSlope,ite_true,zero_mul,zero_add,
    zero_ne_one,ite_false,signedFirstRight]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem signed_load_slope_right (S : SpectralPort ι)
    (v : SignedBlockIndex ι→ℝ) (i : ι) :
    (signedLoadSlope S *ᵥ v) (i,1)=S.column i*signedFirstLeft S v := by
  rw [signedFirstLeft,Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  simp only [Fin.sum_univ_two,Matrix.row_apply,signedLoadSlope,ite_true,zero_mul,add_zero,
    one_ne_zero,ite_false]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_signed_load_slope_work (S : SpectralPort ι) (v : SignedBlockIndex ι→ℝ) :
    v ⬝ᵥ (signedLoadSlope S *ᵥ v)=2*signedFirstLeft S v*signedFirstRight S v := by
  rw [dotProduct,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,signed_load_slope_left,signed_load_slope_right,
    Finset.sum_add_distrib]
  have h₀ : (∑ i, v (i,0)*(S.column i*signedFirstRight S v))=
      signedFirstRight S v*signedFirstLeft S v := by
    calc
      _ = signedFirstRight S v * (∑ i, S.column i*v (i,0)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := rfl
  have h₁ : (∑ i, v (i,1)*(S.column i*signedFirstLeft S v))=
      signedFirstLeft S v*signedFirstRight S v := by
    calc
      _ = signedFirstLeft S v * (∑ i, S.column i*v (i,1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := rfl
  rw [h₀,h₁]
  ring

theorem actual_signed_feynman_hellmann (S : SpectralPort ι) (r : ℝ)
    (μ : ℝ→ℝ) (v : ℝ→SignedBlockIndex ι→ℝ) (μ' : ℝ) (u : SignedBlockIndex ι→ℝ)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (u i) r)
    (hμ : HasDerivAt μ μ' r) (hn : v r ⬝ᵥ v r=1)
    (he : ∀ᶠ t in nhds r, realSignedScalarBody S t *ᵥ v t=μ t • v t) :
    μ'=2*signedFirstLeft S (v r)*signedFirstRight S (v r) := by
  let D := realSignedScalarBody S r
  have hL (i : SignedBlockIndex ι) :
      HasDerivAt (fun t => (realSignedScalarBody S t *ᵥ v t) i)
        ((signedLoadSlope S *ᵥ v r) i+(D *ᵥ u) i) r := by
    simpa [Matrix.mulVec_apply,dotProduct,Finset.sum_add_distrib,D] using
      (HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
        (actual_signed_body_entry_hasDerivAt S r i j).mul (hv j))
  have hR (i : SignedBlockIndex ι) :
      HasDerivAt (fun t => μ t*v t i) (μ'*v r i+μ r*u i) r :=
    hμ.mul (hv i)
  have hEntry (i : SignedBlockIndex ι) :
      (signedLoadSlope S *ᵥ v r) i+(D *ᵥ u) i=μ'*v r i+μ r*u i := by
    have hloc : (fun t => (realSignedScalarBody S t *ᵥ v t) i) =ᶠ[nhds r]
        (fun t => μ t*v t i) := he.mono fun t ht => congrFun ht i
    exact (hL i).unique ((hR i).congr_of_eventuallyEq hloc)
  have heq : signedLoadSlope S *ᵥ v r + D *ᵥ u=μ' • v r+μ r • u :=
    funext hEntry
  have hPair := congrArg (dotProduct (v r)) heq
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,hn,smul_eq_mul,mul_one] at hPair
  have ht : Dᵀ=D := by
    have hh : Dᴴ=D := (actual_real_signed_body_is_hermitian S r).eq
    ext i j
    have hi := congrArg (fun A : Matrix (SignedBlockIndex ι) (SignedBlockIndex ι) ℝ => A i j) hh
    simpa [Matrix.conjTranspose_apply,Matrix.transpose_apply] using hi
  have hc : v r ⬝ᵥ (D *ᵥ u)=μ r*(v r ⬝ᵥ u) := by
    rw [←ht,Matrix.dotProduct_transpose_mulVec,he.self_of_nhds,dotProduct_smul,smul_eq_mul,
      dotProduct_comm u]
  rw [hc,smul_eq_mul] at hPair
  rw [←actual_signed_load_slope_work]
  linarith only [hPair]

theorem actual_positive_squared_mass_derivative (S : SpectralPort ι) (r m : ℝ)
    (v : SignedBlockIndex ι→ℝ) (dm : ℝ) (hm : 0<m) (hr : r≠0)
    (he : realSignedScalarBody S r *ᵥ v=m • v)
    (hFH : dm=2*signedFirstLeft S v*signedFirstRight S v) :
    (2*m*dm)/(2*r)=dressedFluxScale S m*(signedFirstLeft S v)^2 := by
  have hright : signedFirstRight S v=r*dressedPhi S m*signedFirstLeft S v := by
    unfold signedFirstRight dressedPhi
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [actual_dressed_positive_eigenvector_lower_row S r m hm v he]
    unfold SpectralPort.p
    ring
  rw [hFH,hright,dressedFluxScale]
  field_simp
  <;> ring

#print axioms actual_signed_feynman_hellmann
#print axioms actual_positive_squared_mass_derivative
end SAQG.Full.Dynamics
