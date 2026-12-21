import Foundation.CartanDiagonalFlow

/-! Actual constructive realization of arbitrary positive C¹ chiral
flux profiles on the open compact null bulk. The two commuting
Cartan directions have exact trace norms 2 and 6, included in the
profile speeds. This is not a periodic/sewn existence result. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino ComplexConjugate
namespace SAQG.Foundation.WessZumino

def openCartanAxisU : Mat3 := Matrix.diagonal ![Complex.I,-Complex.I,0]
def openCartanAxisV : Mat3 := Matrix.diagonal ![Complex.I,Complex.I,-2*Complex.I]

theorem openCartanAxes_norm_cross :
    cutTracePair openCartanAxisU openCartanAxisU = 2 ∧
    cutTracePair openCartanAxisV openCartanAxisV = 6 ∧
    cutTracePair openCartanAxisU openCartanAxisV = 0 ∧
    comm openCartanAxisU openCartanAxisV = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [cutTracePair,openCartanAxisU,Matrix.diagonal_mul_diagonal,Fin.sum_univ_three,Complex.mul_re,Complex.I_mul_I]
  · norm_num [cutTracePair,openCartanAxisV,Matrix.diagonal_mul_diagonal,Fin.sum_univ_three,Complex.mul_re,Complex.I_mul_I]
  · norm_num [cutTracePair,openCartanAxisU,openCartanAxisV,Matrix.diagonal_mul_diagonal,
      Fin.sum_univ_three,Complex.mul_re,Complex.I_mul_I]
  · simp only [comm,openCartanAxisU,openCartanAxisV,Matrix.diagonal_mul_diagonal,mul_comm]
    exact sub_self _

def openCartanAngles (α β : ℝ → ℝ) (x : StripPoint) : Fin 3 → ℝ :=
  ![α x.1+β x.2,-α x.1+β x.2,-2*β x.2]

theorem openCartanAngles_contDiff (α β : ℝ → ℝ) (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (i : Fin 3) : ContDiff ℝ 2 (fun x => openCartanAngles α β x i) := by
  have ha : ContDiff ℝ 2 (fun x : StripPoint => α x.1) := hα.comp contDiff_fst
  have hb : ContDiff ℝ 2 (fun x : StripPoint => β x.2) := hβ.comp contDiff_snd
  fin_cases i
  · exact ha.add hb
  · exact ha.neg.add hb
  · exact (contDiff_const : ContDiff ℝ 2 (fun _ : StripPoint => (-2:ℝ))).mul hb

theorem openCartanAngles_sum (α β : ℝ → ℝ) (x : StripPoint) :
    openCartanAngles α β x 0 + openCartanAngles α β x 1 + openCartanAngles α β x 2 = 0 := by
  change α x.1+β x.2+(-α x.1+β x.2)+(-2*β x.2)=0
  ring

noncomputable def openCartanField (α β : ℝ → ℝ) (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) :
    SmoothSU3 StripPoint :=
  cartanPhaseField (openCartanAngles α β) (openCartanAngles_contDiff α β hα hβ)
    (openCartanAngles_sum α β)

theorem openCartanAngles_derivative (α β : ℝ → ℝ) (hα : Differentiable ℝ α)
    (hβ : Differentiable ℝ β) (x a : StripPoint) (i : Fin 3) :
    dR (fun y => openCartanAngles α β y i) x a =
      ![deriv α x.1*a.1+deriv β x.2*a.2,-(deriv α x.1*a.1)+deriv β x.2*a.2,
        -2*(deriv β x.2*a.2)] i := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R := ContinuousLinearMap.snd ℝ ℝ ℝ
  have ha : HasFDerivAt (fun y : StripPoint => α y.1) (deriv α x.1 • L) x :=
    (hα x.1).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt
  have hb : HasFDerivAt (fun y : StripPoint => β y.2) (deriv β x.2 • R) x :=
    (hβ x.2).hasDerivAt.comp_hasFDerivAt x R.hasFDerivAt
  fin_cases i
  · change dR (fun y => openCartanAngles α β y 0) x a = _
    have h : HasFDerivAt (fun y => openCartanAngles α β y 0) _ x := ha.add hb
    rw [dR,h.fderiv]
    rfl
  · change dR (fun y => openCartanAngles α β y 1) x a = _
    have h : HasFDerivAt (fun y => openCartanAngles α β y 1) _ x := ha.neg.add hb
    rw [dR,h.fderiv]
    rfl
  · change dR (fun y => openCartanAngles α β y 2) x a = _
    have h : HasFDerivAt (fun y => openCartanAngles α β y 2) _ x := hb.const_mul (-2)
    rw [dR,h.fderiv]
    rfl

theorem openCartanField_currents (α β : ℝ → ℝ) (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (x : StripPoint) :
    current (openCartanField α β hα hβ) x stripTime = deriv α x.1 • openCartanAxisU ∧
    current (openCartanField α β hα hβ) x stripSpace = deriv β x.2 • openCartanAxisV := by
  constructor
  · unfold openCartanField openCartanAxisU
    rw [cartanPhaseField_current,← Matrix.diagonal_smul]
    apply congrArg (fun v : Fin 3 → ℂ => Matrix.diagonal v)
    funext i
    rw [openCartanAngles_derivative α β (hα.differentiable (by decide)) (hβ.differentiable (by decide))]
    fin_cases i <;> norm_num [stripTime,Complex.real_smul]
  · unfold openCartanField openCartanAxisV
    rw [cartanPhaseField_current,← Matrix.diagonal_smul]
    apply congrArg (fun v : Fin 3 → ℂ => Matrix.diagonal v)
    funext i
    rw [openCartanAngles_derivative α β (hα.differentiable (by decide)) (hβ.differentiable (by decide))]
    fin_cases i <;> norm_num [stripSpace,Complex.real_smul] <;> ring

noncomputable def openFluxSpeed (σ m : ℝ) (Φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (Φ s/(σ*m))

noncomputable def openFluxAngle (σ m : ℝ) (Φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in 0..s, openFluxSpeed σ m Φ t

theorem openFluxSpeed_contDiff (σ m : ℝ) (hσ : 0 < σ) (hm : 0 < m)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hpos : ∀ s, 0 < Φ s) :
    ContDiff ℝ 1 (openFluxSpeed σ m Φ) :=
  (hΦ.div_const _).sqrt (fun s => (div_pos (hpos s) (mul_pos hσ hm)).ne')

theorem openFluxAngle_hasDerivAt (σ m : ℝ) (hσ : 0 < σ) (hm : 0 < m)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hpos : ∀ s, 0 < Φ s) (s : ℝ) :
    HasDerivAt (openFluxAngle σ m Φ) (openFluxSpeed σ m Φ s) s := by
  have h := (openFluxSpeed_contDiff σ m hσ hm Φ hΦ hpos).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    (h.stronglyMeasurableAtFilter volume (nhds s)) h.continuousAt

theorem openFluxAngle_contDiff (σ m : ℝ) (hσ : 0 < σ) (hm : 0 < m)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hpos : ∀ s, 0 < Φ s) :
    ContDiff ℝ 2 (openFluxAngle σ m Φ) := by
  have h := openFluxAngle_hasDerivAt σ m hσ hm Φ hΦ hpos
  rw [show (2 : WithTop ℕ∞) = 1+1 by decide,contDiff_succ_iff_deriv]
  refine ⟨fun s => (h s).differentiableAt,by simp,?_⟩
  rw [show deriv (openFluxAngle σ m Φ) = openFluxSpeed σ m Φ from funext (fun s => (h s).deriv)]
  exact openFluxSpeed_contDiff σ m hσ hm Φ hΦ hpos

theorem openCartanField_openProfiles_exist (σ : ℝ) (hσ : 0 < σ)
    (Φ Ψ : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hp : ∀ s, 0 < Φ s) (hq : ∀ s, 0 < Ψ s) :
    ∃ U : SmoothSU3 StripPoint, ∀ x : StripPoint,
      compactNullFlux U σ stripTime x = Φ x.1 ∧
      compactNullFlux U σ stripSpace x = Ψ x.2 ∧
      cutTracePair (current U x stripTime) (current U x stripSpace) = 0 ∧
      localCompactFieldCoefficient U ungaugedChart (nullKineticCoefficients σ) (σ/3)
        x stripTime stripSpace = 0 := by
  let α := openFluxAngle σ 2 Φ
  let β := openFluxAngle σ 6 Ψ
  let hα : ContDiff ℝ 2 α := openFluxAngle_contDiff σ 2 hσ (by norm_num) Φ hΦ hp
  let hβ : ContDiff ℝ 2 β := openFluxAngle_contDiff σ 6 hσ (by norm_num) Ψ hΨ hq
  let U := openCartanField α β hα hβ
  refine ⟨U,fun x => ?_⟩
  have hC := openCartanField_currents α β hα hβ x
  have hu (s : ℝ) : deriv α s = openFluxSpeed σ 2 Φ s :=
    (openFluxAngle_hasDerivAt σ 2 hσ (by norm_num) Φ hΦ hp s).deriv
  have hv (s : ℝ) : deriv β s = openFluxSpeed σ 6 Ψ s :=
    (openFluxAngle_hasDerivAt σ 6 hσ (by norm_num) Ψ hΨ hq s).deriv
  obtain ⟨hAA,hBB,hAB,_⟩ := openCartanAxes_norm_cross
  refine ⟨?_,?_,?_,?_⟩
  · unfold compactNullFlux
    change σ*cutTracePair (current (openCartanField α β hα hβ) x stripTime) _ = _
    rw [hC.1,cutTracePair_smul_left,cutTracePair_smul_right,hAA,hu]
    have h : (openFluxSpeed σ 2 Φ x.1)^2 = Φ x.1/(σ*2) :=
      Real.sq_sqrt (div_nonneg (hp _).le (by positivity))
    calc
      _ = σ*2*(openFluxSpeed σ 2 Φ x.1)^2 := by ring
      _ = _ := by rw [h]; field_simp [hσ.ne']
  · unfold compactNullFlux
    change σ*cutTracePair (current (openCartanField α β hα hβ) x stripSpace) _ = _
    rw [hC.2,cutTracePair_smul_left,cutTracePair_smul_right,hBB,hv]
    have h : (openFluxSpeed σ 6 Ψ x.2)^2 = Ψ x.2/(σ*6) :=
      Real.sq_sqrt (div_nonneg (hq _).le (by positivity))
    calc
      _ = σ*6*(openFluxSpeed σ 6 Ψ x.2)^2 := by ring
      _ = _ := by rw [h]; field_simp [hσ.ne']
  · change cutTracePair (current (openCartanField α β hα hβ) x stripTime)
      (current (openCartanField α β hα hβ) x stripSpace) = _
    rw [hC.1,hC.2,cutTracePair_smul_left,cutTracePair_smul_right,hAB,mul_zero,mul_zero]
  · have he : (fun s => current U (x.1,s) stripTime) =
        fun _ : ℝ => deriv α x.1 • openCartanAxisU := by
      funext s
      exact (openCartanField_currents α β hα hβ (x.1,s)).1
    have hd := stripDs_hasDerivAt (fun y => current U y stripTime)
      (current_contDiff_one U stripTime) x.1 x.2
    rw [he] at hd
    have hz : dcurrent U x stripSpace stripTime = 0 := hd.unique (hasDerivAt_const x.2 _)
    rw [ungauged_nullCompactFieldCoefficient,hz,smul_zero,neg_zero]

end SAQG.Foundation.WessZumino
