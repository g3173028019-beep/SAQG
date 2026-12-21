import Foundation.VariableAuxiliaryStrip
import Foundation.VariableFaceBoundaryWork

/-! Exact compact variation of the loaded determinant action.
The independent variation of the induced spacetime metric is
retained. Freezing the coefficient only within the compact
differential at one point is distinct from freezing the coefficient
field along the ribbon. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def loadedCompactGamma (κ : ℝ) (q : Sym2 ℝ) (L R : Mat3) : Sym2 ℝ :=
  ⟨q.tt+κ*cutTracePair L L,q.ts+κ*cutTracePair L R,q.ss+κ*cutTracePair R R⟩

noncomputable def loadedCompactAreaDensity (T κ : ℝ) (q : Sym2 ℝ) (L R : Mat3) : ℝ :=
  -T*Real.sqrt (-(loadedCompactGamma κ q L R).det)

noncomputable def gammaVariationCofactor (G H : Sym2 ℝ) : ℝ :=
  G.ss*H.tt-2*G.ts*H.ts+G.tt*H.ss

theorem auxKineticValues_regular_explicit (T κ : ℝ) (G : Sym2 ℝ) (hG : G.det < 0) :
    auxKineticValues T κ G =
      ⟨(T*κ/Real.sqrt (-G.det))*G.ss,-(T*κ/Real.sqrt (-G.det))*G.ts,
        (T*κ/Real.sqrt (-G.det))*G.tt⟩ := by
  let η := Real.sqrt (-G.det)
  have hη : 0 < η := Real.sqrt_pos.2 (neg_pos.mpr hG)
  have hη_sq : η^2 = -G.det := Real.sq_sqrt (neg_nonneg.mpr hG.le)
  have hfac : ((-T)*κ*η)/G.det = T*κ/η := by
    field_simp [hG.ne,hη.ne']
    linear_combination (-T*κ)*hη_sq
  have he (z : ℝ) : ((-T)*κ*η)*(z/G.det) = (T*κ/η)*z := by
    calc
      _ = (((-T)*κ*η)/G.det)*z := by ring
      _ = _ := by rw [hfac]
  unfold auxKineticValues auxiliaryInverse
  change Sym2.mk (((-T)*κ*η)*(G.ss/G.det)) (((-T)*κ*η)*(-G.ts/G.det))
    (((-T)*κ*η)*(G.tt/G.det)) = _
  rw [he,he,he,mul_neg,neg_mul]

theorem compactKineticDensity_derivative_in_gram (c : Sym2 ℝ) {f g : E → Mat3} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    dR (fun y => compactKineticDensity c (f y) (g y)) x v =
      (c.tt*dR (fun y => cutTracePair (f y) (f y)) x v +
        (2*c.ts)*dR (fun y => cutTracePair (f y) (g y)) x v +
        c.ss*dR (fun y => cutTracePair (g y) (g y)) x v)/2 := by
  have hff := cutTracePair_diff hf hf
  have hfg := cutTracePair_diff hf hg
  have hgg := cutTracePair_diff hg hg
  let A := fun y => c.tt*cutTracePair (f y) (f y)
  let B := fun y => (2*c.ts)*cutTracePair (f y) (g y)
  let C := fun y => c.ss*cutTracePair (g y) (g y)
  have hA : DifferentiableAt ℝ A x := hff.const_mul c.tt
  have hB : DifferentiableAt ℝ B x := hfg.const_mul (2*c.ts)
  have hC : DifferentiableAt ℝ C x := hgg.const_mul c.ss
  have he : (fun y => compactKineticDensity c (f y) (g y)) =
      fun y => (1/2:ℝ)*(A y+B y+C y) := by
    funext y
    unfold compactKineticDensity A B C
    ring
  rw [he,dR_const_mul (f := fun y => A y+B y+C y) _ ((hA.add hB).add hC),
    dR_add (f := fun y => A y+B y) (g := C) (hA.add hB) hC,dR_add hA hB]
  unfold A B C
  rw [dR_const_mul _ hff,dR_const_mul _ hfg,dR_const_mul _ hgg]
  ring

theorem loadedCompactGammaDet_differentiable (κ : ℝ) (q : C1FaceCoefficients E)
    {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => (loadedCompactGamma κ (q.form y) (f y) (g y)).det) x := by
  have hA := (q.tt_smooth.differentiable (by decide) x).add ((cutTracePair_diff hf hf).const_mul κ)
  have hB := (q.ts_smooth.differentiable (by decide) x).add ((cutTracePair_diff hf hg).const_mul κ)
  have hC := (q.ss_smooth.differentiable (by decide) x).add ((cutTracePair_diff hg hg).const_mul κ)
  exact (hA.mul hC).sub (hB.mul hB)

theorem loadedCompactGammaDet_derivative (κ : ℝ) (q : C1FaceCoefficients E)
    {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    let G := loadedCompactGamma κ (q.form x) (f x) (g x)
    dR (fun y => (loadedCompactGamma κ (q.form y) (f y) (g y)).det) x v =
      gammaVariationCofactor G (q.direction x v) +
        κ*(G.ss*dR (fun y => cutTracePair (f y) (f y)) x v -
          2*G.ts*dR (fun y => cutTracePair (f y) (g y)) x v +
          G.tt*dR (fun y => cutTracePair (g y) (g y)) x v) := by
  dsimp only
  let A := fun y => (q.form y).tt+κ*cutTracePair (f y) (f y)
  let B := fun y => (q.form y).ts+κ*cutTracePair (f y) (g y)
  let C := fun y => (q.form y).ss+κ*cutTracePair (g y) (g y)
  have hff := cutTracePair_diff hf hf
  have hfg := cutTracePair_diff hf hg
  have hgg := cutTracePair_diff hg hg
  have hqA := q.tt_smooth.differentiable (by decide) x
  have hqB := q.ts_smooth.differentiable (by decide) x
  have hqC := q.ss_smooth.differentiable (by decide) x
  have hA : DifferentiableAt ℝ A x := hqA.add (hff.const_mul κ)
  have hB : DifferentiableAt ℝ B x := hqB.add (hfg.const_mul κ)
  have hC : DifferentiableAt ℝ C x := hqC.add (hgg.const_mul κ)
  change dR (fun y => A y*C y-B y*B y) x v =
    (C x*dR (fun y => (q.form y).tt) x v-2*B x*dR (fun y => (q.form y).ts) x v+
      A x*dR (fun y => (q.form y).ss) x v)+κ*_
  have hAC : DifferentiableAt ℝ (fun y => A y*C y) x := hA.mul hC
  have hBB : DifferentiableAt ℝ (fun y => B y*B y) x := hB.mul hB
  rw [dR_real_sub hAC hBB v,dR_real_mul hA hC v,dR_real_mul hB hB v]
  unfold A B C
  rw [dR_add hqA (hff.const_mul κ),dR_add hqB (hfg.const_mul κ),dR_add hqC (hgg.const_mul κ),
    dR_const_mul _ hff,dR_const_mul _ hfg,dR_const_mul _ hgg]
  unfold loadedCompactGamma
  dsimp only
  ring

theorem dR_areaSqrtDet (T : ℝ) {D : E → ℝ} {x : E} (v : E)
    (hd : DifferentiableAt ℝ D x) (hD : D x < 0) :
    dR (fun y => -T*Real.sqrt (-D y)) x v =
      T/(2*Real.sqrt (-D x))*dR D x v := by
  have hn : 0 < -D x := neg_pos.mpr hD
  have hNeg : HasFDerivAt (fun y => -D y) (-fderiv ℝ D x) x := hd.hasFDerivAt.neg
  have hRoot : HasFDerivAt (fun y => Real.sqrt (-D y))
      ((1/(2*Real.sqrt (-D x))) • (-fderiv ℝ D x)) x :=
    (Real.hasDerivAt_sqrt hn.ne').comp_hasFDerivAt x hNeg
  have hA : HasFDerivAt (fun y => -T*Real.sqrt (-D y))
      ((-T) • ((1/(2*Real.sqrt (-D x))) • (-fderiv ℝ D x))) x :=
    hRoot.const_mul (-T)
  rw [dR,hA.fderiv]
  change (-T)*((1/(2*Real.sqrt (-D x)))*(-(fderiv ℝ D x v))) =
    (T/(2*Real.sqrt (-D x)))*(fderiv ℝ D x v)
  ring

theorem loadedCompactAreaDensity_determinant_derivative (T κ : ℝ) (q : C1FaceCoefficients E)
    {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : E) (hD : (loadedCompactGamma κ (q.form x) (f x) (g x)).det < 0) :
    dR (fun y => loadedCompactAreaDensity T κ (q.form y) (f y) (g y)) x v =
      T/(2*Real.sqrt (-(loadedCompactGamma κ (q.form x) (f x) (g x)).det)) *
        dR (fun y => (loadedCompactGamma κ (q.form y) (f y) (g y)).det) x v := by
  exact dR_areaSqrtDet T v (loadedCompactGammaDet_differentiable κ q hf hg) hD

/-- The first variation of the real determinant equals a compact
variation with the actual coefficient frozen at the evaluation
point, plus independent work of the induced spacetime metric.
This does not freeze the coefficient along an owner. -/
theorem loadedCompactAreaDensity_variation (T κ : ℝ) (q : C1FaceCoefficients E)
    {f g : E → Mat3} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : E) (hD : (loadedCompactGamma κ (q.form x) (f x) (g x)).det < 0) :
    let G := loadedCompactGamma κ (q.form x) (f x) (g x)
    dR (fun y => loadedCompactAreaDensity T κ (q.form y) (f y) (g y)) x v =
      dR (fun y => compactKineticDensity (auxKineticValues T κ G) (f y) (g y)) x v +
        (T/(2*Real.sqrt (-G.det)))*gammaVariationCofactor G (q.direction x v) := by
  dsimp only
  rw [loadedCompactAreaDensity_determinant_derivative T κ q hf hg v hD,
    loadedCompactGammaDet_derivative κ q hf hg v,compactKineticDensity_derivative_in_gram _ hf hg v,
    auxKineticValues_regular_explicit T κ _ hD]
  dsimp only
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end SAQG.Foundation.WessZumino
