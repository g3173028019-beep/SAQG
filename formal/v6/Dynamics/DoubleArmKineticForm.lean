import Dynamics.DoubleArmKinetic

/-! Literal frozen-load kinetic completion of the admitted single
exchange vertex. The measured W†W is a source premise; the ordered
positivity and the completion are deductions. -/
noncomputable section
open Matrix Set SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.DoubleArm

def actualSharedKinetic {κ : Type*} [Fintype κ] (P : GuideSupport) (N : ℕ)
    (M X a b : ℝ) (W : Matrix κ (Fin (N+1)) ℝ) (r : κ→ℝ) (h : State N) : ℝ :=
  let X₁ := normalizedSpinOne N
  let T := W *ᵥ (X₁ *ᵥ h)
  (r+T) ⬝ᵥ (r+T) +
    (measuredNormalF P M X a b*normSq h-energy (X₁*physicalArmWorkMatrix P N M X a b*X₁) h)

/-- Original ordered contact completion on the full real spin space.
No condition that the physical Fp and X₁ commute is used. -/
theorem actual_shared_kinetic_positive_and_expands {κ : Type*} [Fintype κ]
    (P : GuideSupport) (N : ℕ) (M X a b d : ℝ)
    (hN : 0<N) (hM : 0<M) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ i ∈ P.levels, d ≤ i.mass^2) (W : Matrix κ (Fin (N+1)) ℝ)
    (hW : Wᵀ*W=physicalArmWorkMatrix P N M X a b) (r : κ→ℝ) (h : State N) :
    let T := W *ᵥ (normalizedSpinOne N *ᵥ h)
    0≤actualSharedKinetic P N M X a b W r h ∧
      actualSharedKinetic P N M X a b W r h=
        r ⬝ᵥ r+2*(r ⬝ᵥ T)+measuredNormalF P M X a b*normSq h := by
  intro T
  let X₁ := normalizedSpinOne N
  let F := physicalArmWorkMatrix P N M X a b
  have hXs : X₁ᵀ=X₁ := by simp [X₁,normalizedSpinOne,spinOne_symmetric]
  have hOrd := (actual_ordered_guide_operator_reserve P N M X a b d hN hM hX ha hb hd hg h).2
  have hSquare : 0≤(r+T)⬝ᵥ(r+T) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun _ _=>mul_self_nonneg _
  unfold actualSharedKinetic
  refine ⟨add_nonneg hSquare (sub_nonneg.2 hOrd),?_⟩
  let u := X₁ *ᵥ h
  have hT : T⬝ᵥT=energy (X₁*F*X₁) h := by
    calc
      _ = u⬝ᵥ(Wᵀ *ᵥ (W *ᵥ u)) := (Matrix.dotProduct_transpose_mulVec W u (W *ᵥ u)).symm
      _ = u⬝ᵥ(F *ᵥ u) := by rw [Matrix.mulVec_mulVec,hW]
      _ = (F *ᵥ u)⬝ᵥu := dotProduct_comm _ _
      _ = h⬝ᵥ(X₁ *ᵥ (F *ᵥ u)) := by
        simpa only [hXs] using (Matrix.dotProduct_transpose_mulVec X₁ h (F *ᵥ u)).symm
      _ = _ := by unfold energy u; rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  change (r+T)⬝ᵥ(r+T)+
    (measuredNormalF P M X a b*normSq h-energy (X₁*F*X₁) h)=_
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm T r,hT]
  ring

#print axioms actual_shared_kinetic_positive_and_expands
end SAQG.Full.Dynamics.DoubleArm
