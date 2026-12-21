import Dynamics.ComplianceCone

/-! §20 translation at equal low-energy compliance. Rather than assuming
an inverse chart for the decreasing compliance, this proves its strict
supporting inequality in the true original gap coordinate. -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace SAQG.Full.Dynamics.ComplianceCone

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (C : α → ℝ) (hC : Measurable C) (hC₀ : ∀ᵐ q ∂μ, 0 ≤ C q)

include hC hC₀ in
theorem shift_ratio_strictMono (hμ : μ ≠ 0) (v : ℝ) (hv : 0 < v) (n : ℕ) :
    StrictMonoOn (fun x => moment μ C (x+v) (n+1)/moment μ C x (n+1)) (Ioi 0) := by
  let f := fun x => Real.log (moment μ C x (n+1))
  let g := fun x => f (x+v)-f x
  have hf (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ f x :=
    ((moment_hasDeriv μ C hC hC₀ x hx n).log
      (moment_pos μ C hC hC₀ hμ x hx _).ne').differentiableAt
  have hstrict := (compliance_log_strictConvex μ C hC hC₀ hμ n).strictMonoOn_deriv hf
  have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g (deriv f (x+v)-deriv f x) x := by
    have H := (hf (x+v) (by linarith)).hasDerivAt.comp x ((hasDerivAt_id x).add_const v)
    have H' : HasDerivAt (fun y => f (y+v)) (deriv f (x+v)) x := by
      simpa only [id_eq,mul_one,Function.comp_def] using H
    change HasDerivAt ((fun y => f (y+v))-f) (deriv f (x+v)-deriv f x) x
    exact H'.sub (hf x hx).hasDerivAt
  have hmono : StrictMonoOn g (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · intro x hx
      exact (hg x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx₀ : 0 < x := interior_subset hx
      rw [(hg x hx₀).deriv]
      exact sub_pos.2 (hstrict hx₀ (show 0 < x+v by linarith) (by linarith))
  have hE (x : ℝ) (hx : 0 < x) :
      Real.exp (g x) = moment μ C (x+v) (n+1)/moment μ C x (n+1) := by
    unfold g f
    rw [Real.exp_sub, Real.exp_log (moment_pos μ C hC hC₀ hμ (x+v) (by linarith) _),
      Real.exp_log (moment_pos μ C hC hC₀ hμ x hx _)]
  intro x hx y hy hxy
  change moment μ C (x+v) (n+1)/moment μ C x (n+1) <
    moment μ C (y+v) (n+1)/moment μ C y (n+1)
  rw [← hE x hx, ← hE y hy]
  exact Real.exp_lt_exp.mpr (hmono hx hy hxy)

def translatedTangent (s r v : ℝ) : ℝ :=
  moment μ C (s+v) 1 - moment μ C (r+v) 1 -
    (moment μ C (r+v) 2 / moment μ C r 2) * (moment μ C s 1 - moment μ C r 1)

include hC hC₀ in
theorem translatedTangent_strict_neg (hμ : μ ≠ 0) (s r v : ℝ)
    (hs : 0 < s) (hr : 0 < r) (hv : 0 < v) (hne : s ≠ r) :
    translatedTangent μ C s r v < 0 := by
  let T := fun t => translatedTangent μ C t r v
  let R := fun t => moment μ C (t+v) 2 / moment μ C t 2
  have hm := shift_ratio_strictMono μ C hC hC₀ hμ v hv 1
  have hD (t : ℝ) (ht : 0 < t) :
      HasDerivAt T (moment μ C t 2 * (R r-R t)) t := by
    have H := (moment_hasDeriv μ C hC hC₀ (t+v) (by linarith) 0).comp t
        ((hasDerivAt_id t).add_const v)
    have H2 := (moment_hasDeriv μ C hC hC₀ t ht 0).sub_const (moment μ C r 1)
    convert (H.sub_const (moment μ C (r+v) 1)).sub (H2.const_mul (R r)) using 1
    · rfl
    · simp only [id_eq,zero_add,Nat.cast_one,neg_mul,one_mul,mul_one]
      unfold R
      have hn := (moment_pos μ C hC hC₀ hμ t ht 2).ne'
      field_simp [hn] <;> ring
  have hZero : T r = 0 := by unfold T translatedTangent; ring
  change T s < 0
  rw [← hZero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ht : StrictMonoOn T (Icc s r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro t ht
        exact (hD t (hs.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp := hs.trans ht.1
        rw [(hD t hp).deriv]
        exact mul_pos (moment_pos μ C hC hC₀ hμ t hp 2)
          (sub_pos.2 (hm hp hr ht.2))
    exact ht ⟨le_rfl,hlt.le⟩ ⟨hlt.le,le_rfl⟩ hlt
  · have ht : StrictAntiOn T (Icc r s) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · intro t ht
        exact (hD t (hr.trans_le ht.1)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hp := hr.trans ht.1
        rw [(hD t hp).deriv]
        exact mul_neg_of_pos_of_neg (moment_pos μ C hC hC₀ hμ t hp 2)
          (sub_neg.2 (hm hr hp ht.1))
    exact ht ⟨le_rfl,hgt.le⟩ ⟨hgt.le,le_rfl⟩ hgt

#print axioms shift_ratio_strictMono
#print axioms translatedTangent_strict_neg

end SAQG.Full.Dynamics.ComplianceCone
