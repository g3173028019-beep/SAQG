import Quantum.Section05CalibratedComparison

/-! The original line-vs-bulk odd ratio evaluated with two distinct
physical experiments, one and the same reference compliance and density.
The kinematic reversal formula is the prescribed clock readout. -/
noncomputable section
open Set MeasureTheory
namespace SAQG.Quantum.Section05

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def originalOddCompressionAreaRatio (n dB dF : ℝ) : ℝ :=
  (n*|dB|-|dF|)/(n*|dB|+|dF|)

/-- Positive common measured density, genuinely coupled support, and
true nonzero load windows are needed for strictness. The fixed static
matching is an identity on the actual column, not a fitted Euler rate. -/
theorem actual_static_matching_odd_ratio (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ)
    (PL : L.PosDef) (PH : (contactBody m g L).PosDef) (hg : g≠0)
    (hbar M a b x n : ℝ) (hh : 0<hbar) (hM : 0<M) (ha : 0<a) (hb : 0<b)
    (hx : 0≤x) (hn : 0<n) :
    let S := SpectralPort.fromSupport (contactBody m g L) PH (sourceContactColumn ι)
      (source_contact_column_unit (ι:=ι))
    let y := contactStaticMass m g L^2
    let F := fun t=>(M*hbar/(32*Real.pi^2))*S.mixedWork t a b
    let F₀ := fun t=>(M*hbar/(32*Real.pi^2))*
      (∫ l in Ioi (0:ℝ),Real.log (mixedRatio (l+y)⁻¹ t a b))
    let B := actualGuideLineEuler hbar (S.T 0) a b
    let B₀ := actualGuideLineEuler hbar y⁻¹ a b
    let E := lineEulerDerivative hbar y {x:=x,a:=a,b:=b}
    deriv B x=E ∧ deriv B₀ x=E ∧ E<0 ∧
      originalOddCompressionAreaRatio n (deriv B₀ x) (deriv F₀ x) <
        originalOddCompressionAreaRatio n (deriv B x) (deriv F x) := by
  intro S y F F₀ B B₀ E
  have hy : 0<y := sq_pos_of_pos (actual_contact_static_mass_positive m g L PL PH)
  have H := actual_static_matching_calibration m g L PL PH hg hbar M a b x hh hM ha hb hx
  obtain ⟨matchStatic,_,_,_,_,_,_,dPos,dOrder⟩ := H
  have same : S.T 0=y⁻¹ := matchStatic
  have EB₀ : deriv B₀ x=E := (matched_static_euler_exact hbar y a b x hy hx ha.le hb.le).deriv
  have EQ : B=B₀ := by dsimp [B,B₀]; rw [same]
  have EB : deriv B x=E := EQ ▸ EB₀
  have EN : E<0 := by
    unfold E lineEulerDerivative
    have v0 : 0<y+x := by linarith
    have va : 0<y+x+a := by linarith
    have vb : 0<y+x+b := by linarith
    have vab : 0<y+x+a+b := by linarith
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by dsimp; positivity)
  refine ⟨EB,EB₀,EN,?_⟩
  rw [EB,EB₀,originalOddCompressionAreaRatio,originalOddCompressionAreaRatio]
  have hE : 0<n*|E| := mul_pos hn (abs_pos.mpr EN.ne)
  exact odd_ratio_larger_with_smaller_bulk _ _ _ hE dPos.le dOrder

#print axioms actual_static_matching_odd_ratio
end SAQG.Quantum.Section05
