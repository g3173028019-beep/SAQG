import Causal.CanonicalBoundaryTurn

/-! Recovery of the source's signed wedge:angle first-variation formula
directly from the canonical Gram turn on the strict Lorentzian branch. -/
namespace SAQG.Causal
open Filter
open scoped Topology
noncomputable section

theorem canonical_normal_gram_identities {u v g : ℝ}
    (hu : 0<u) (hv : 0<v) (hg : 0<g^2-u*v) :
    normalGramSign g*Real.cosh (canonicalGramTurn u v g)=normalizeGram u v g ∧
    -(√u*√v)*normalGramSign g*Real.sinh (canonicalGramTurn u v g)=√(g^2-u*v) := by
  have hs : (normalGramSign g)^2=1 := by unfold normalGramSign; split <;> norm_num
  have hsabs : normalGramSign g*|g|=g := by
    unfold normalGramSign
    split
    · rename_i h
      rw [abs_of_neg h,neg_one_mul,neg_neg]
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have shp : Real.sinh (canonicalGramTurn u v g)=
      -normalGramSign g * √(g^2-u*v)/(√u*√v) := Real.sinh_arsinh _
  have a := Real.sqrt_pos.2 hu
  have b := Real.sqrt_pos.2 hv
  have C : (Real.cosh (canonicalGramTurn u v g))^2=(g/(√u*√v))^2 := by
    rw [Real.cosh_sq',shp,div_pow,mul_pow,neg_sq,hs,one_mul,Real.sq_sqrt hg.le,div_pow,
      mul_pow,Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
    field_simp [hu.ne',hv.ne']
    ring
  have C' : Real.cosh (canonicalGramTurn u v g)=|g/(√u*√v)| := by
    rw [← Real.sqrt_sq (Real.cosh_pos _).le,C,Real.sqrt_sq_eq_abs]
  constructor
  · rw [C',abs_div,abs_of_pos (mul_pos a b),←mul_div_assoc,hsabs]
    rfl
  · rw [shp]
    calc
      _ = (normalGramSign g)^2*√(g^2-u*v) := by
        field_simp [a.ne',b.ne']
      _ = _ := by rw [hs,one_mul]

theorem canonical_gram_angle_bracket {u v g : ℝ→ℝ} {du dv dg t : ℝ}
    (hu : 0<u t) (hv : 0<v t) (hg : 0<g t^2-u t*v t)
    (DU : HasDerivAt u du t) (DV : HasDerivAt v dv t) (DG : HasDerivAt g dg t) :
    HasDerivAt (fun s => canonicalGramTurn (u s) (v s) (g s))
      (-(1/√(g t^2-u t*v t))*bracket (u t) (v t) (g t) du dv dg) t := by
  have D := canonical_gram_turn_derivative hu hv hg DU DV DG
  dsimp only at D
  have H : (fun s => normalGramSign (g t)*Real.cosh (canonicalGramTurn (u s) (v s) (g s)))
      =ᶠ[𝓝 t] (fun s => normalizeGram (u s) (v s) (g s)) := by
    have eu := DU.continuousAt.eventually (eventually_gt_nhds hu)
    have ev := DV.continuousAt.eventually (eventually_gt_nhds hv)
    have eg := ((DG.continuousAt.pow 2).sub (DU.continuousAt.mul DV.continuousAt)).eventually
      (eventually_gt_nhds hg)
    have es := normal_gram_sign_eventually_constant DG.continuousAt
      (gram_cross_nonzero_of_strict_gap hu hv hg)
    filter_upwards [eu,ev,eg,es] with s hu' hv' hg' hs
    exact hs ▸ (canonical_normal_gram_identities hu' hv' hg').1
  have ang := wedge_angle_derivative hu hv (by norm_num : (0:ℝ)<1) (Real.sqrt_pos.2 hg)
    DU DV DG D H (by rw [div_one]; exact (canonical_normal_gram_identities hu hv hg).2)
  rw [ang] at D
  exact D

#print axioms canonical_gram_angle_bracket
end
end SAQG.Causal
