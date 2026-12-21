import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith

/-! §7 source relational rapidity. The three registered vectors are
transformed together, not projected in an arbitrary prior frame.
Its gain and derivative follow from the true Lorentz quadratic law. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter
namespace SAQG.Quantum.Section07

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def receivedRapidity (B : E →L[ℝ] E →L[ℝ] ℝ) (u e v : E) : ℝ :=
  Real.log (-(B (u-e) v))

theorem original_marked_rapidity_joint_frame
    (B : E →L[ℝ] E →L[ℝ] ℝ) (L : E→L[ℝ]E)
    (hIso : ∀ u v, B (L u) (L v)=B u v) (u e v : E) :
    receivedRapidity B (L u) (L e) (L v)=receivedRapidity B u e v := by
  unfold receivedRapidity
  rw [←map_sub,hIso]

theorem original_marked_rapidity_boost_reading
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u e : E)
    (hu : B u u= -1) (he : B e e=1) (hue : B u e=0) (heu : B e u=0) (b : ℝ) :
    receivedRapidity B u e (Real.cosh b • u+Real.sinh b • e)=b := by
  unfold receivedRapidity
  have h : -(B (u-e) (Real.cosh b • u+Real.sinh b • e))=Real.exp b := by
    rw [←Real.cosh_add_sinh]
    rw [map_sub]
    change -(B u (Real.cosh b • u+Real.sinh b • e)-B e (Real.cosh b • u+Real.sinh b • e))=_
    simp only [map_add,map_smul,smul_eq_mul,hu,he,hue,heu]
    ring
  rw [h,Real.log_exp]

theorem original_marked_rapidity_tangent
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hSym : ∀ u v,B u v=B v u)
    (u e w : E) (U : ℝ→E) (hU₀ : U 0=u) (hU : HasDerivAt U w 0)
    (hu : B u u= -1) (heu : B e u=0)
    (hLorentz : (fun t=>B (U t) (U t))=ᶠ[𝓝 0] (fun _=>-1)) :
    HasDerivAt (fun t=>receivedRapidity B u e (U t)) (B e w) 0 := by
  have hC : HasDerivAt (fun t=>B (U t)) (B w) 0 :=
    B.hasFDerivAt.comp_hasDerivAt 0 hU
  have hSq := HasDerivAt.clm_apply hC hU
  have hSq₀ : deriv (fun t=>B (U t) (U t)) 0=0 := by
    rw [hLorentz.deriv_eq,deriv_const]
  have hw : B u w=0 := by
    have hh := hSq.deriv
    rw [hSq₀,hU₀,hSym w u] at hh
    linarith only [hh]
  have hl : HasDerivAt (fun t=>-(B (u-e) (U t))) (-B (u-e) w) 0 :=
    ((B (u-e)).hasFDerivAt.comp_hasDerivAt 0 hU).neg
  have ha : -(B (u-e) (U 0))=1 := by
    rw [hU₀,map_sub]
    change -(B u u-B e u)=1
    rw [hu,heu,sub_zero,neg_neg]
  have ht := hl.log (by rw [ha]; exact one_ne_zero)
  have hd : -B (u-e) w/(-B (u-e) (U 0))=B e w := by
    rw [ha,map_sub,div_one]
    change -(B u w-B e w)=B e w
    rw [hw,zero_sub,neg_neg]
  rw [hd] at ht
  exact ht

#print axioms original_marked_rapidity_joint_frame
#print axioms original_marked_rapidity_boost_reading
#print axioms original_marked_rapidity_tangent
end SAQG.Quantum.Section07
