import Release.WeightedVolterraSlab
import Release.ConformalScalarKG

/-! A single compact de Sitter conformal-time slab for all real
momenta and mass squares, with a jointly continuous chosen solution.
The Bielecki rate grows with the actual mass and momentum; the
fixed-point contraction itself is uniformly 1/2. -/
namespace SAQG.Release.ConformalScalarKG
open Set SAQG.Release.WeightedVolterra ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 1300000

def phaseCoeff (q : ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 + q •
    (0 : (ℝ×ℝ)→L[ℝ]ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem phaseCoeff_apply (q : ℝ) (z : ℝ×ℝ) :
    phaseCoeff q z=(z.2,-q*z.1) := by
  ext <;> simp [phaseCoeff,mul_comm]

theorem phaseCoeff_norm (q Q : ℝ) (hQ : 1≤Q) (hq : |q|≤Q) : ‖phaseCoeff q‖≤Q := by
  have hQ0 : 0≤Q := zero_le_one.trans hQ
  apply ContinuousLinearMap.opNorm_le_bound _ hQ0
  intro z
  rw [phaseCoeff_apply,Prod.norm_def,max_le_iff]
  refine ⟨?_,?_⟩
  · calc
      ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
      _ ≤ Q*‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hQ
  · change ‖-q*z.1‖≤_
    rw [norm_mul,norm_neg,Real.norm_eq_abs q]
    exact mul_le_mul hq (norm_fst_le z) (norm_nonneg _) hQ0

def slabPotential (T : ℝ) (z : (ℝ×ℝ) × Icc (0:ℝ) T) : ℝ :=
  z.1.1^2+(z.1.2-2)*(deSitterScale z.2)^2

def slabMajorant (T : ℝ) (p : ℝ×ℝ) : ℝ :=
  1+p.1^2+|p.2-2| *(deSitterScale T)^2

theorem scale_continuous_subtype (T : ℝ) (hT₁ : T<1) :
    Continuous (fun t : Icc (0:ℝ) T => deSitterScale t) := by
  unfold deSitterScale
  have h : Continuous (fun t : Icc (0:ℝ) T => 1-(t:ℝ)) := by fun_prop
  exact h.inv₀ (fun t => (sub_pos.mpr (t.2.2.trans_lt hT₁)).ne')

theorem slabPotential_continuous (T : ℝ) (hT₁ : T<1) : Continuous (slabPotential T) := by
  unfold slabPotential
  have hA := (scale_continuous_subtype T hT₁).comp
    (continuous_snd : Continuous (@Prod.snd (ℝ×ℝ) (Icc (0:ℝ) T)))
  exact ((continuous_fst.comp continuous_fst).pow 2).add
    (((continuous_snd.comp continuous_fst).sub continuous_const).mul (hA.pow 2))

theorem slabMajorant_one (T : ℝ) (p : ℝ×ℝ) : 1≤slabMajorant T p := by
  unfold slabMajorant
  linarith [sq_nonneg p.1,mul_nonneg (abs_nonneg (p.2-2)) (sq_nonneg (deSitterScale T))]

theorem slabPotential_bound (T : ℝ) (hT₁ : T<1) (z : (ℝ×ℝ) × Icc (0:ℝ) T) :
    |slabPotential T z|≤slabMajorant T z.1 := by
  have ht : (z.2:ℝ)<1 := z.2.2.2.trans_lt hT₁
  have ha : deSitterScale z.2≤deSitterScale T :=
    (inv_le_inv₀ (sub_pos.mpr ht) (sub_pos.mpr hT₁)).2 (sub_le_sub_left z.2.2.2 _)
  have haSq := pow_le_pow_left₀ (deSitterScale_pos ht).le ha 2
  unfold slabPotential slabMajorant
  calc
    _ ≤ |z.1.1^2|+|(z.1.2-2)*(deSitterScale z.2)^2| := abs_add_le _ _
    _ = z.1.1^2+|z.1.2-2| *(deSitterScale z.2)^2 := by
      rw [abs_of_nonneg (sq_nonneg z.1.1),abs_mul,abs_of_nonneg (sq_nonneg (deSitterScale z.2))]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left haSq (abs_nonneg (z.1.2-2))]

def deSitterData (T : ℝ) (hT : 0≤T) (hT₁ : T<1) : SlabData (ℝ×ℝ) (ℝ×ℝ) T where
  time_nonneg := hT
  coeff := ⟨fun z => phaseCoeff (slabPotential T z), by
    unfold phaseCoeff
    exact continuous_const.add ((slabPotential_continuous T hT₁).smul continuous_const)⟩
  majorant := ⟨slabMajorant T, by unfold slabMajorant; fun_prop⟩
  majorant_pos p := zero_lt_one.trans_le (slabMajorant_one T p)
  coeff_bound z := phaseCoeff_norm _ _ (slabMajorant_one T _) (slabPotential_bound T hT₁ z)

theorem deSitter_joint_shared_modes (T : ℝ) (hT : 0≤T) (hT₁ : T<1) :
    ∃ U : ((ℝ×ℝ)×ℝ) → ℝ×ℝ, Continuous U ∧ (∀ p m, U ((p,m),0)=(0,1)) ∧
      ∀ p m t, t∈Icc (0:ℝ) T →
        HasDerivAt (fun s => (U ((p,m),s)).1) ((U ((p,m),t)).2) t ∧
        HasDerivAt (fun s => (U ((p,m),s)).2)
          (-(p^2+(m-2)*(deSitterScale t)^2)*(U ((p,m),t)).1) t := by
  obtain ⟨U,hU,h0,hD⟩ := (deSitterData T hT hT₁).joint_linear_slab (0,1)
  refine ⟨U,hU,fun p m => h0 (p,m),?_⟩
  intro p m t ht
  have H := hD (p,m) t ht
  change HasDerivAt (fun s => U ((p,m),s))
    (phaseCoeff (p^2+(m-2)*(deSitterScale t)^2) (U ((p,m),t))) t at H
  rw [phaseCoeff_apply] at H
  constructor
  · have HD := H.hasFDerivAt.fst.hasDerivAt
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one] at HD
    exact HD
  · have HD := H.hasFDerivAt.snd.hasDerivAt
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one] at HD
    exact HD

#print axioms deSitter_joint_shared_modes
end
end SAQG.Release.ConformalScalarKG
