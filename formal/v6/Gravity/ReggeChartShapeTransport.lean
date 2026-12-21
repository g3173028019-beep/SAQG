import Gravity.ReggeChartInterpolation

/-! Actual physical affine-coordinate change, reconstructed from the
images of the same registered vertices. A quantitative lower bound
makes the transported simplex invertible and supplies its normalized
inverse bound. This is a per-cell fact, distinct from global atlas gluing. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000

theorem linear_norm_lower_of_close
    (J L : Coord→L[ℝ] Coord) (μ ε : ℝ) (hclose : ‖J-L‖≤ε)
    (hL : ∀ z, μ*‖z‖≤‖L z‖) (z : Coord) : (μ-ε)*‖z‖≤‖J z‖ := by
  have hdz : ‖L z-J z‖≤ε*‖z‖ := by
    rw [norm_sub_rev]
    exact ((J-L).le_opNorm z).trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
  have hx : ‖L z‖≤‖J z‖+ε*‖z‖ := by
    have he : L z=J z+(L z-J z) := by abel
    conv_lhs => rw [he]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hdz)
  linarith only [hL z,hx,sub_mul μ ε ‖z‖]

theorem exists_equiv_of_linear_lower (J : Coord→L[ℝ] Coord) (m : ℝ)
    (hm : 0<m) (hJ : ∀ z,m*‖z‖≤‖J z‖) :
    ∃ Φ : Coord≃L[ℝ] Coord,
      (Φ : Coord→L[ℝ] Coord)=J ∧ ‖(Φ.symm : Coord→L[ℝ] Coord)‖≤1/m := by
  have hi : Function.Injective J.toLinearMap := by
    intro x y he
    have hz : J (x-y)=0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr he
    have hn := hJ (x-y)
    rw [hz,norm_zero] at hn
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hn hm))
  let Φ := (LinearEquiv.ofBijective J.toLinearMap ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hΦ : (Φ : Coord→L[ℝ] Coord)=J := by ext x; rfl
  refine ⟨Φ,hΦ,ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro x
  have hh := hJ (Φ.symm x)
  have he : J (Φ.symm x)=x := by rw [←hΦ]; exact Φ.apply_symm_apply x
  rw [he] at hh
  calc
    ‖Φ.symm x‖ ≤ ‖x‖/m := (le_div_iff₀ hm).2 (by simpa [mul_comm] using hh)
    _ = (1/m)*‖x‖ := by ring

def rescalingEquiv (K : ℝ) (hK : 0<K) : Coord≃L[ℝ] Coord :=
  (LinearEquiv.smulOfNeZero ℝ Coord (K⁻¹) (inv_ne_zero hK.ne')).toContinuousLinearEquiv

theorem rescalingEquiv_apply (K : ℝ) (hK : 0<K) (x : Coord) :
    rescalingEquiv K hK x=K⁻¹ • x := rfl

theorem rescalingEquiv_symm_apply (K : ℝ) (hK : 0<K) (x : Coord) :
    (rescalingEquiv K hK).symm x=K • x := by
  apply (rescalingEquiv K hK).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,rescalingEquiv_apply,smul_smul,
    inv_mul_cancel₀ hK.ne',one_smul]

def AffineCell.transportCell (S : AffineCell) (Ψ : Coord→Coord) (J : Coord≃L[ℝ] Coord)
    (K : ℝ) (hK : 0<K) (hJ : ‖(J : Coord→L[ℝ] Coord)‖≤K) : AffineCell where
  base := Ψ S.base
  h := K*S.h
  h_nonneg := mul_nonneg hK.le S.h_nonneg
  frame := (S.frame.trans J).trans (rescalingEquiv K hK)
  unitEdge := by
    intro i j
    change ‖rescalingEquiv K hK (J (S.frame (refVertex j-refVertex i)))‖≤1
    rw [rescalingEquiv_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hK.le)]
    calc
      _ ≤ K⁻¹*K :=
        mul_le_mul_of_nonneg_left
          (((J : Coord→L[ℝ] Coord).le_opNorm _).trans
            ((mul_le_mul_of_nonneg_left (S.unitEdge i j) (norm_nonneg _)).trans
              ((mul_one _).trans_le hJ))) (inv_nonneg.mpr hK.le)
      _ = _ := inv_mul_cancel₀ hK.ne'

theorem AffineCell.transportCell_vertex (S : AffineCell) (Ψ : Coord→Coord)
    (J : Coord≃L[ℝ] Coord) (K : ℝ) (hK : 0<K) (hJ : ‖(J : Coord→L[ℝ] Coord)‖≤K)
    (h : 0<S.h) (hExact : (J : Coord→L[ℝ] Coord)=S.vertexJacobian Ψ) (i : Vtx) :
    (S.transportCell Ψ J K hK hJ).vertex i=Ψ (S.vertex i) := by
  have h0 : S.vertex none=S.base := by simp [AffineCell.vertex,refVertex]
  have hSpoke : S.h • S.frame (refVertex i)=S.vertex i-S.vertex none := by
    rw [S.side_vector]
    simp [AffineCell.dir,refVertex]
  change Ψ S.base+(K*S.h) • rescalingEquiv K hK (J (S.frame (refVertex i)))=_
  rw [rescalingEquiv_apply,smul_smul,show K*S.h*K⁻¹=S.h by field_simp [hK.ne'],
    ←map_smul,hSpoke]
  have hApp (x : Coord) : J x=S.vertexJacobian Ψ x := congrArg (fun A : Coord→L[ℝ] Coord => A x) hExact
  rw [hApp,S.vertexJacobian_spoke h Ψ i,h0]
  abel

theorem AffineCell.transportCell_inverse_bound (S : AffineCell) (Ψ : Coord→Coord)
    (J : Coord≃L[ℝ] Coord) (K C M : ℝ) (hK : 0<K) (hC : 0≤C) (hM : 0≤M)
    (hJ : ‖(J : Coord→L[ℝ] Coord)‖≤K) (hJinv : ‖(J.symm : Coord→L[ℝ] Coord)‖≤M)
    (hShape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ‖((S.transportCell Ψ J K hK hJ).frame.symm : Coord→L[ℝ] Coord)‖≤C*M*K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖S.frame.symm (J.symm ((rescalingEquiv K hK).symm x))‖≤_
  rw [rescalingEquiv_symm_apply]
  calc
    _ ≤ C*‖J.symm (K • x)‖ :=
      ((S.frame.symm : Coord→L[ℝ] Coord).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hShape (norm_nonneg _))
    _ ≤ C*(M*(K*‖x‖)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have h := ((J.symm : Coord→L[ℝ] Coord).le_opNorm (K • x)).trans
        (mul_le_mul_of_nonneg_right hJinv (norm_nonneg _))
      simpa only [ContinuousLinearEquiv.coe_coe,norm_smul,Real.norm_of_nonneg hK.le] using h
    _ = _ := by ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
