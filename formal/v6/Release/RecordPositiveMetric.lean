import Release.RecordKineticPair

/-! The rank-one correction to the incoming kinetic norm can be absorbed by
an explicit positive-square-root coordinate map, before completing the mass
form in an ordinary Hilbert space. -/
namespace SAQG.Release.RecordPositiveMetric
open scoped InnerProductSpace
noncomputable section
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def gapRoot (χ : ℝ) (v : G) : ℝ := Real.sqrt (1-χ*‖v‖^2)
def weight (χ : ℝ) (v : G) : ℝ := χ/(1+gapRoot χ v)
def coordinate (χ : ℝ) (v g : G) : G :=
  g-((weight χ v : ℂ)*inner ℂ v g) • v

theorem coefficient_identities (χ : ℝ) (v : G) (hκ : 0<1-χ*‖v‖^2) :
    0<gapRoot χ v ∧ weight χ v*‖v‖^2=1-gapRoot χ v ∧
      2*weight χ v-weight χ v^2*‖v‖^2=χ := by
  have hμ : 0<gapRoot χ v := Real.sqrt_pos.2 hκ
  have hμ₂ : gapRoot χ v^2=1-χ*‖v‖^2 := Real.sq_sqrt hκ.le
  have hd : 1+gapRoot χ v ≠ 0 := by linarith
  have hw : weight χ v*(1+gapRoot χ v)=χ := by
    unfold weight
    exact div_mul_cancel₀ _ hd
  have hz : weight χ v*‖v‖^2=1-gapRoot χ v := by
    unfold weight
    rw [div_mul_eq_mul_div, div_eq_iff hd]
    nlinarith only [hμ₂]
  exact ⟨hμ,hz,by calc
    2*weight χ v-weight χ v^2*‖v‖^2 =
        weight χ v*(2-weight χ v*‖v‖^2) := by ring
    _ = χ := by rw [hz, show 2-(1-gapRoot χ v)=1+gapRoot χ v by ring,hw]⟩

theorem coordinate_inner (χ : ℝ) (v g h : G) (hκ : 0<1-χ*‖v‖^2) :
    inner ℂ (coordinate χ v g) (coordinate χ v h) =
      inner ℂ g h-(χ:ℂ)*star (inner ℂ v g)*inner ℂ v h := by
  have he := congrArg Complex.ofReal (coefficient_identities χ v hκ).2.2
  push_cast at he
  have hv : inner ℂ v v = (‖v‖:ℂ)^2 := inner_self_eq_norm_sq_to_K v
  have hg : inner ℂ g v = star (inner ℂ v g) := by simpa using (inner_conj_symm g v).symm
  unfold coordinate
  rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_smul_left,inner_smul_left,
    inner_smul_right,inner_smul_right,hv,hg]
  simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
  linear_combination -((starRingEnd ℂ) (inner ℂ v g)*inner ℂ v h)*he

#print axioms coefficient_identities
#print axioms coordinate_inner
end
end SAQG.Release.RecordPositiveMetric
