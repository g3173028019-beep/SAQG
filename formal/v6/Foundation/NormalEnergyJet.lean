import Dynamics.Sheet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The actual positive loaded-sheet square-root Hamiltonian on a
fixed constant-metric local target (the inner product includes
the compact load). The lapse depends only on the ambient
linear projection, and the physical local two-form shifts
canonical momentum. No bracket formula is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def shellRad (T : ℝ) (p q : E) : ℝ :=
  ⟪p,p⟫ + T^2 * ⟪q,q⟫

noncomputable def shellEnergy (T : ℝ) (p q : E) : ℝ := Real.sqrt (shellRad T p q)

theorem shellEnergy_pos (T : ℝ) (p q : E) (h : 0 < shellRad T p q) : 0 < shellEnergy T p q :=
  Real.sqrt_pos.2 h

theorem shellEnergy_is_prior_energy (D : SAQG.Full.Dynamics.SheetPoint ℝ)
    (p q : E) (hp : D.pNormSq = ⟪p,p⟫) (hq : D.shell.zz = ⟪q,q⟫) :
    shellEnergy D.tension p q = D.energy := by
  unfold shellEnergy shellRad
  rw [← hp,← hq,← D.energy_shell,Real.sqrt_sq_eq_abs,abs_of_pos D.future_energy]

theorem shellEnergy_hasDerivAt (T : ℝ) {p q : ℝ → E} {p' q' : E} {t : ℝ}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) (h : 0 < shellRad T (p t) (q t)) :
    HasDerivAt (fun y => shellEnergy T (p y) (q y))
      ((⟪p t,p'⟫+T^2*⟪q t,q'⟫)/shellEnergy T (p t) (q t)) t := by
  have hr : HasDerivAt (fun y => shellRad T (p y) (q y))
      ((⟪p t,p'⟫ + ⟪p',p t⟫) + T^2 * (⟪q t,q'⟫ + ⟪q',q t⟫)) t :=
    HasDerivAt.add (HasDerivAt.inner ℝ hp hp) (HasDerivAt.const_mul (T^2) (HasDerivAt.inner ℝ hq hq))
  have he := (Real.hasDerivAt_sqrt h.ne').comp t hr
  have hEne : shellEnergy T (p t) (q t) ≠ 0 := (shellEnergy_pos T _ _ h).ne'
  have hh : HasDerivAt (fun y => shellEnergy T (p y) (q y))
      ((1/(2*shellEnergy T (p t) (q t))) *
       ((⟪p t,p'⟫ + ⟪p',p t⟫) + T^2 * (⟪q t,q'⟫+⟪q',q t⟫))) t := he
  convert hh using 1
  rw [real_inner_comm p' (p t),real_inner_comm q' (q t)]
  field_simp
  <;> ring

abbrev LocalTwoForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E

def IsSkewPotential (B : LocalTwoForm E) : Prop :=
  ∀ z p q, ⟪B z p,q⟫ = -⟪p,B z q⟫

theorem skewPotential_diagonal (B : LocalTwoForm E) (hB : IsSkewPotential B) (z p : E) :
    ⟪B z p,p⟫ = 0 := by
  have h := hB z p p
  rw [real_inner_comm (B z p) p] at h
  linarith

noncomputable def mechanicalMomentum (B : LocalTwoForm E) (z q pCan : E) : E := pCan-B z q

noncomputable def normalJetDensity (T : ℝ) (B : LocalTwoForm E) (base : E →L[ℝ] X)
    (N : X → ℝ) (z q pCan : E) : ℝ :=
  N (base z) * shellEnergy T (mechanicalMomentum B z q pCan) q

noncomputable def lapseMomentumGradient (T : ℝ) (B : LocalTwoForm E) (base : E →L[ℝ] X)
    (N : X → ℝ) (z q pCan : E) : E :=
  let p := mechanicalMomentum B z q pCan
  (N (base z)/shellEnergy T p q) • p

noncomputable def lapseCanonicalJetGradient (T : ℝ) (B : LocalTwoForm E) (base : E →L[ℝ] X)
    (N : X → ℝ) (z q pCan : E) : E :=
  let p := mechanicalMomentum B z q pCan
  (N (base z)*T^2/shellEnergy T p q) • q + B z (lapseMomentumGradient T B base N z q pCan)

noncomputable def lapsePositionGradient (T : ℝ) (B : LocalTwoForm E) (base : E →L[ℝ] X)
    (N : X → ℝ) (z q pCan u : E) : ℝ :=
  shellEnergy T (mechanicalMomentum B z q pCan) q * fderiv ℝ N (base z) (base u) -
    ⟪lapseMomentumGradient T B base N z q pCan, (fderiv ℝ B z u) q⟫

noncomputable def normalJetVariation (T : ℝ) (B : LocalTwoForm E) (base : E →L[ℝ] X)
    (N : X → ℝ) (z q pCan u u' v : E) : ℝ :=
  lapsePositionGradient T B base N z q pCan u +
    ⟪lapseMomentumGradient T B base N z q pCan,v⟫ +
    ⟪lapseCanonicalJetGradient T B base N z q pCan,u'⟫

theorem normalJetDensity_hasDerivAt (T : ℝ) (B : LocalTwoForm E)
    (base : E →L[ℝ] X) (N : X → ℝ) (hskew : IsSkewPotential B)
    {z q pc : ℝ → E} {u u' v : E} {t : ℝ}
    (hB : DifferentiableAt ℝ B (z t)) (hN : DifferentiableAt ℝ N (base (z t)))
    (hz : HasDerivAt z u t) (hq : HasDerivAt q u' t) (hp : HasDerivAt pc v t)
    (hreg : 0 < shellRad T (mechanicalMomentum B (z t) (q t) (pc t)) (q t)) :
    HasDerivAt (fun s => normalJetDensity T B base N (z s) (q s) (pc s))
      (normalJetVariation T B base N (z t) (q t) (pc t) u u' v) t := by
  have hB' : HasDerivAt (fun y => B (z y)) (fderiv ℝ B (z t) u) t :=
    hB.hasFDerivAt.comp_hasDerivAt t hz
  have hpc : HasDerivAt (fun s => mechanicalMomentum B (z s) (q s) (pc s))
      (v-((fderiv ℝ B (z t) u) (q t)+B (z t) u')) t := by
    unfold mechanicalMomentum
    exact HasDerivAt.sub hp (HasDerivAt.clm_apply hB' hq)
  have hE := shellEnergy_hasDerivAt T hpc hq hreg
  have hN' : HasDerivAt (fun s => N (base (z s))) (fderiv ℝ N (base (z t)) (base u)) t :=
    hN.hasFDerivAt.comp_hasDerivAt t (base.hasFDerivAt.comp_hasDerivAt t hz)
  have hd := HasDerivAt.mul hN' hE
  unfold normalJetDensity normalJetVariation lapsePositionGradient lapseCanonicalJetGradient lapseMomentumGradient
  convert hd using 1
  simp only [map_smul,inner_add_left,inner_add_right,inner_sub_right,real_inner_smul_left]
  rw [hskew (z t) (mechanicalMomentum B (z t) (q t) (pc t)) u']
  ring

end SAQG.Foundation.NormalCut
