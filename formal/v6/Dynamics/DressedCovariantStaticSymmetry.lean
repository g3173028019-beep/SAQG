import Dynamics.DressedCovariantSidebands
import Dynamics.OrderedChiralVertex

/-! The point spectrum of the explicitly assumed complete conjugation
is unchanged. Its finite isolated positive sideband pole cannot be
removed by any contact contribution continuous at that pole. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

def covariantSimilarity {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (U : V≃ₗ[ℂ]V) (H : Module.End ℂ V) : Module.End ℂ V :=
  U.toLinearMap.comp (H.comp U.symm.toLinearMap)

theorem actual_covariant_conjugation_point_spectrum
    {V : Type*} [AddCommMonoid V] [Module ℂ V] (U : V≃ₗ[ℂ]V) (H : Module.End ℂ V) (e : ℂ) :
    (∃ v : V,v≠0 ∧ covariantSimilarity U H v=e • v) ↔
    (∃ v : V,v≠0 ∧ H v=e • v) := by
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨U.symm v,?_ ,?_⟩
    · intro h
      apply hv
      rw [← U.apply_symm_apply v,h,map_zero]
    · apply U.injective
      change U (H (U.symm v))=U (e • U.symm v)
      rw [map_smul,U.apply_symm_apply]
      exact he
  · rintro ⟨v,hv,he⟩
    refine ⟨U v,?_ ,?_⟩
    · intro h
      exact hv (U.injective (h.trans (map_zero U).symm))
    · change U (H (U.symm (U v)))=e • U v
      rw [U.symm_apply_apply,he,map_smul]

theorem actual_covariant_chiral_lower_left_transfer
    {μ : Type*} [Fintype μ] [DecidableEq μ] (A B K : Matrix μ μ ℂ)
    (hA : star A=A) (ε : ℝ) :
    let X := Complex.I • A
    let U := NormedSpace.exp (ε • X)
    let V := NormedSpace.exp ((-ε) • X)
    let Q := Matrix.fromBlocks V 0 0 U
    (Q*Matrix.fromBlocks K B B (-K)*Qᴴ).toBlocks₂₁=signedVertexMass X B ε := by
  intro X U V Q
  have hX : star X = -X := by
    simp only [X,star_smul,hA,Complex.star_def,Complex.conj_I,neg_smul]
  have hV : Vᴴ=U := by
    change star (NormedSpace.exp ((-ε) • X))=NormedSpace.exp (ε • X)
    rw [NormedSpace.star_exp,star_smul,star_trivial,hX,smul_neg,neg_smul,neg_neg]
  rw [show Qᴴ = Matrix.fromBlocks U 0 0 Uᴴ by
    unfold Q
    rw [Matrix.fromBlocks_conjTranspose,hV]
    simp only [Matrix.conjTranspose_zero]]
  unfold Q signedVertexMass
  simp only [Matrix.fromBlocks_multiply,Matrix.toBlocks_fromBlocks₂₁,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,U]

theorem actual_covariant_scalar_rotation_preserves_canonical_pairing
    {μ : Type*} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ ℂ)
    (hA : star A=A) (ε : ℝ) (p dq : μ→ℂ) :
    let U := NormedSpace.exp (ε • (Complex.I • A))
    star (U *ᵥ p) ⬝ᵥ (U *ᵥ dq)=star p ⬝ᵥ dq := by
  intro U
  have hX : star (Complex.I • A) = -(Complex.I • A) := by
    simp only [star_smul,hA,Complex.star_def,Complex.conj_I,neg_smul]
  have hU : Uᴴ*U=1 :=
    (Unitary.mem_iff.mp (signed_vertex_unity (Complex.I • A) hX ε)).1
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]

#print axioms actual_covariant_scalar_rotation_preserves_canonical_pairing

theorem finite_covariant_isolated_line_survives_contact
    {L : Type*} [Fintype L] [DecidableEq L] (E w : L→ℝ) (i : L) (P : ℝ→ℝ)
    (hP : ContinuousAt P (-(E i)^2))
    (hdis : ∀ j, j≠i → (E j)^2≠(E i)^2) :
    Tendsto (fun z => (z+(E i)^2)*(DressedCovariance.quotient E w z + P z))
      (𝓝[≠] (-(E i)^2)) (𝓝 (2*w i*E i)) := by
  let z₀ := -(E i)^2
  let l := 𝓝[≠] z₀
  let T := fun (j : L) (z : ℝ) => (z+(E i)^2)*(w j*(E j/(E j^2+z)))
  have hzNe : ∀ᶠ z in l,z+(E i)^2≠0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    intro h
    have hz' : z≠z₀ := hz
    exact hz' (by dsimp only [z₀]; linarith only [h])
  have hZ : Tendsto (fun z : ℝ => z+(E i)^2) l (𝓝 0) := by
    have H : ContinuousAt (fun z : ℝ => z+(E i)^2) z₀ :=
      continuousAt_id.add continuousAt_const
    have he : z₀+(E i)^2=0 := neg_add_cancel _
    simpa only [he] using H.tendsto.mono_left nhdsWithin_le_nhds
  have hT (j : L) : Tendsto (T j) l (𝓝 (if j=i then w i*E i else 0)) := by
    by_cases h : j=i
    · subst j
      rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hzNe] with z hz
      unfold T
      field_simp [show E i^2+z≠0 from (add_comm z _ ▸ hz)]
      ring
    · rw [ite_eq_right h]
      have hd : E j^2+z₀≠0 := by
        intro hc
        exact hdis j h (by dsimp only [z₀] at hc; linarith only [hc])
      have H : ContinuousAt (fun z : ℝ => w j*(E j/(E j^2+z))) z₀ :=
        continuousAt_const.mul (continuousAt_const.div
          (continuousAt_const.add continuousAt_id) hd)
      have HH := hZ.mul (H.tendsto.mono_left (show l ≤ 𝓝 z₀ from nhdsWithin_le_nhds))
      simpa only [T,zero_mul] using HH
  have hSum : Tendsto (fun z => 2*(∑ j,T j z)) l (𝓝 (2*w i*E i)) := by
    have H := (tendsto_finsetSum Finset.univ (fun j _ => hT j)).const_mul (2:ℝ)
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_assoc] using H
  have hLoc := hZ.mul (hP.tendsto.mono_left (show l≤𝓝 z₀ from nhdsWithin_le_nhds))
  have H := hSum.add hLoc
  have he (z : ℝ) :
      2*(∑ j,T j z)+(z+E i^2)*P z =
        (z+E i^2)*(DressedCovariance.quotient E w z+P z) := by
    unfold DressedCovariance.quotient T
    rw [← Finset.mul_sum]
    ring
  have H' := H.congr he
  simpa using H'

#print axioms actual_covariant_conjugation_point_spectrum
#print axioms actual_covariant_chiral_lower_left_transfer
#print axioms finite_covariant_isolated_line_survives_contact
end SAQG.Full.Dynamics
