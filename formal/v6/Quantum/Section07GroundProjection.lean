import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Original §7, lines 1517–1553; the ground/excitation operator bound
for an arbitrary joint state. The assumptions are per-guide gap,
centered lever fluctuation on its ground subspace, and the source
excited-block form bound. No product restriction on the tested state. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace BigOperators
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def measuredExpectation (L : E →ₗ[ℂ] E) (f : E) : ℝ := (⟪f,L f⟫_ℂ).re

/-- The same copied guide in the joint guide/rail Hilbert space. Energy
and lever have their measured ground value subtracted. These are the
source one-guide operator premises, not an assumed bound on the
expectation of a joint state. -/
structure GroundSlot (Δ σ cK : ℝ) where
  Q : E →ₗ[ℂ] E
  excessEnergy : E →ₗ[ℂ] E
  meanSubtractedLever : E →ₗ[ℂ] E
  Q_symmetric : Q.IsSymmetric
  Q_idempotent : ∀ f, Q (Q f) = Q f
  energy_symmetric : excessEnergy.IsSymmetric
  lever_symmetric : meanSubtractedLever.IsSymmetric
  energy_ground : ∀ g, Q g=0 → excessEnergy g=0
  energy_gap : ∀ q, Q q=q → Δ * ‖q‖^2≤measuredExpectation excessEnergy q
  lever_ground_centered : ∀ g, Q g=0 → measuredExpectation meanSubtractedLever g=0
  lever_ground_fluctuation : ∀ g, Q g=0 → ‖meanSubtractedLever g‖≤σ*‖g‖
  lever_excited_form : ∀ q, Q q=q →
    |measuredExpectation meanSubtractedLever q|≤cK*measuredExpectation excessEnergy q

private theorem projection_cross (Q : E →ₗ[ℂ] E) (hQ : Q.IsSymmetric)
    (q g : E) (hq : Q q=q) (hg : Q g=0) : ⟪g,q⟫_ℂ=0 := by
  rw [←hq,←hQ g q,hg,inner_zero_left]

private theorem projection_energy (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (g q : E) (hg : H g=0) :
    measuredExpectation H (g+q)=measuredExpectation H q := by
  unfold measuredExpectation
  rw [map_add,hg,zero_add,inner_add_left,←hH g q,hg,inner_zero_left,zero_add]

private theorem lever_projection_re (L : E →ₗ[ℂ] E) (hL : L.IsSymmetric)
    (g q : E) (hg : measuredExpectation L g=0) :
    measuredExpectation L (g+q)=2*(⟪q,L g⟫_ℂ).re+measuredExpectation L q := by
  unfold measuredExpectation at hg ⊢
  have he : (⟪g,L q⟫_ℂ).re=(⟪q,L g⟫_ℂ).re := by
    rw [←hL g q]
    exact inner_re_symm (𝕜:=ℂ) (L g) q
  rw [map_add,inner_add_left,inner_add_right,inner_add_right]
  simp only [Complex.add_re]
  linarith only [he,hg]

theorem original_arbitrary_state_excited_probability {Δ σ cK : ℝ}
    (S : GroundSlot (E:=E) Δ σ cK) (f : E) :
    (⟪f,S.Q f⟫_ℂ).re=‖S.Q f‖^2 ∧
      Δ*‖S.Q f‖^2≤measuredExpectation S.excessEnergy f := by
  let q := S.Q f
  let g := f-q
  have hdecomp : f=g+q := (sub_add_cancel f q).symm
  have hq : S.Q q=q := S.Q_idempotent f
  have hg : S.Q g=0 := by simp only [g,map_sub,hq,q,sub_self]
  have hOrth : ⟪g,q⟫_ℂ=0 := projection_cross S.Q S.Q_symmetric q g hq hg
  have hPhysical : measuredExpectation S.excessEnergy f=measuredExpectation S.excessEnergy q :=
    hdecomp ▸ projection_energy S.excessEnergy S.energy_symmetric g q (S.energy_ground g hg)
  refine ⟨?_,(S.energy_gap q hq).trans_eq hPhysical.symm⟩
  change (⟪f,q⟫_ℂ).re=‖q‖^2
  conv_lhs => rw [hdecomp]
  rw [inner_add_left,hOrth,zero_add]
  rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ)]
  change ((Complex.ofReal ‖q‖)^2).re=‖q‖^2
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem original_arbitrary_state_single_guide_bound {Δ σ cK : ℝ}
    (S : GroundSlot (E:=E) Δ σ cK) (hσ : 0≤σ) (f : E) (hf : ‖f‖=1) :
    |measuredExpectation S.meanSubtractedLever f|≤
      2*σ*‖S.Q f‖+cK*measuredExpectation S.excessEnergy f := by
  let q := S.Q f
  let g := f-q
  have hdecomp : f=g+q := (sub_add_cancel f q).symm
  have hq : S.Q q=q := S.Q_idempotent f
  have hg : S.Q g=0 := by simp only [g,map_sub,hq,q,sub_self]
  have hOrth : ⟪g,q⟫_ℂ=0 := projection_cross S.Q S.Q_symmetric q g hq hg
  have hsum : ‖g‖^2+‖q‖^2=1 := by
    have he : ‖g+q‖=1 := hdecomp ▸ hf
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℂ) g q hOrth
    rw [he] at hnorm
    simpa only [pow_two,one_mul] using hnorm.symm
  have hgn : ‖g‖≤1 := by nlinarith only [hsum,sq_nonneg ‖q‖,norm_nonneg g]
  have hPhysical : measuredExpectation S.excessEnergy f=measuredExpectation S.excessEnergy q :=
    hdecomp ▸ projection_energy S.excessEnergy S.energy_symmetric g q (S.energy_ground g hg)
  have hCross : |(⟪q,S.meanSubtractedLever g⟫_ℂ).re|≤σ*‖q‖ :=
    calc
      _ ≤ ‖⟪q,S.meanSubtractedLever g⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖q‖*‖S.meanSubtractedLever g‖ := norm_inner_le_norm _ _
      _ ≤ ‖q‖*(σ*‖g‖) := mul_le_mul_of_nonneg_left
        (S.lever_ground_fluctuation g hg) (norm_nonneg _)
      _ ≤ ‖q‖*(σ*1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgn hσ) (norm_nonneg _)
      _ = σ*‖q‖ := by rw [mul_one,mul_comm]
  have hLever : measuredExpectation S.meanSubtractedLever f =
      2*(⟪q,S.meanSubtractedLever g⟫_ℂ).re+
        measuredExpectation S.meanSubtractedLever q :=
    hdecomp ▸ lever_projection_re S.meanSubtractedLever S.lever_symmetric g q (S.lever_ground_centered g hg)
  rw [hLever, hPhysical]
  refine (abs_add_le _ _).trans (add_le_add ?_ (S.lever_excited_form q hq))
  rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),mul_assoc]
  exact mul_le_mul_of_nonneg_left hCross (by norm_num)

theorem original_arbitrary_entangled_guide_bound {N : Type*} [Fintype N]
    {Δ σ cK ε : ℝ} (S : N→GroundSlot (E:=E) Δ σ cK)
    (hΔ : 0<Δ) (hσ : 0≤σ) (hK : 0≤cK) (f : E) (hf : ‖f‖=1)
    (hE : (∑ j,measuredExpectation (S j).excessEnergy f)≤ε) :
    (∑ j, (⟪f,(S j).Q f⟫_ℂ).re)≤ε/Δ ∧
      |∑ j,measuredExpectation (S j).meanSubtractedLever f|≤
        2*σ*Real.sqrt ((Fintype.card N : ℝ)*ε/Δ)+cK*ε := by
  let p (i : N) := ‖(S i).Q f‖
  have hGap : Δ*(∑ j,p j ^ 2)≤ε := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => (original_arbitrary_state_excited_probability (S i) f).2).trans hE
  have hSum : (∑ j,p j^2)≤ε/Δ := (le_div_iff₀ hΔ).2 (by simpa only [mul_comm] using hGap)
  refine ⟨?_,?_⟩
  · simpa only [(original_arbitrary_state_excited_probability _ _).1] using hSum
  · have hC : (∑ j,p j)≤Real.sqrt ((Fintype.card N : ℝ)*ε/Δ) := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : N=>(1:ℝ)) p
      simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
      rw [←Real.sqrt_mul (Nat.cast_nonneg _)] at h
      exact h.trans (Real.sqrt_le_sqrt (by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)))
    calc
      _ ≤ ∑ j, |measuredExpectation (S j).meanSubtractedLever f| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j,(2*σ*p j+cK*measuredExpectation (S j).excessEnergy f) :=
        Finset.sum_le_sum (fun j _=>original_arbitrary_state_single_guide_bound (S j) hσ f hf)
      _ = 2*σ*(∑ j,p j)+cK*(∑ j,measuredExpectation (S j).excessEnergy f) := by
        simp only [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hC (by positivity))
        (mul_le_mul_of_nonneg_left hE hK)

#print axioms original_arbitrary_state_excited_probability
#print axioms original_arbitrary_state_single_guide_bound
#print axioms original_arbitrary_entangled_guide_bound
end SAQG.Quantum.Section07
