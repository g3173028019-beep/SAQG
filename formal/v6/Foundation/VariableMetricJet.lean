import Foundation.NormalTangentialBracket

/-! Variable positive target metric on a fixed coordinate chart.
The Hilbert pairing here is the auxiliary coordinate pairing;
physical raising/lowering uses the actual target metric and its
true inverse. The inverse variation is derived from the identity,
not assumed. The supplied connection is metric compatible when
its displayed structure theorem applies. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

structure SmoothTargetMetric (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  lower : E → E →L[ℝ] E
  raise : E → E →L[ℝ] E
  lower_smooth : ContDiff ℝ 1 lower
  raise_smooth : ContDiff ℝ 1 raise
  lower_raise : ∀ z p, lower z (raise z p) = p
  raise_lower : ∀ z q, raise z (lower z q) = q
  lower_symmetric : ∀ z p q, ⟪lower z p,q⟫ = ⟪p,lower z q⟫
  lower_positive : ∀ z p, p ≠ 0 → 0 < ⟪lower z p,p⟫

namespace SmoothTargetMetric

theorem raise_symmetric (G : SmoothTargetMetric E) (z p q : E) :
    ⟪G.raise z p,q⟫ = ⟪p,G.raise z q⟫ := by
  calc
    _ = ⟪G.raise z p,G.lower z (G.raise z q)⟫ := by rw [G.lower_raise]
    _ = ⟪G.lower z (G.raise z p),G.raise z q⟫ := (G.lower_symmetric z _ _).symm
    _ = _ := by rw [G.lower_raise]

theorem raise_derivative_inverse (G : SmoothTargetMetric E) (z u p : E) :
    (fderiv ℝ G.raise z u) p = -G.raise z ((fderiv ℝ G.lower z u) (G.raise z p)) := by
  have hl : HasDerivAt (fun t : ℝ => z+t • u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
  have hl0 : z+(0:ℝ) • u=z := by simp
  have hdg : HasDerivAt (fun t : ℝ => G.lower (z+t • u)) (fderiv ℝ G.lower z u) 0 := by
    have hg : HasFDerivAt G.lower (fderiv ℝ G.lower z) (z+(0:ℝ) • u) := by
      rw [hl0]
      exact (G.lower_smooth.differentiable (by decide) z).hasFDerivAt
    exact hg.comp_hasDerivAt 0 hl
  have hdi : HasDerivAt (fun t : ℝ => G.raise (z+t • u)) (fderiv ℝ G.raise z u) 0 := by
    have hi : HasFDerivAt G.raise (fderiv ℝ G.raise z) (z+(0:ℝ) • u) := by
      rw [hl0]
      exact (G.raise_smooth.differentiable (by decide) z).hasFDerivAt
    exact hi.comp_hasDerivAt 0 hl
  have hpi : HasDerivAt (fun t : ℝ => G.raise (z+t • u) p) ((fderiv ℝ G.raise z u) p) 0 := by
    simpa using hdi.clm_apply (hasDerivAt_const (0:ℝ) p)
  have h := hdg.clm_apply hpi
  have he : (fun t : ℝ => G.lower (z+t • u) (G.raise (z+t • u) p)) = fun _ => p :=
    funext (fun t => G.lower_raise (z+t • u) p)
  rw [he,hl0] at h
  have hh := h.unique (hasDerivAt_const (0:ℝ) p)
  have hneg := eq_neg_of_add_eq_zero_right hh
  have hI := congrArg (fun q => G.raise z q) hneg
  rw [G.raise_lower,map_neg] at hI
  exact hI

end SmoothTargetMetric

/-- Chart coefficients of a compatible connection. No curvature,
torsion, field evolution, or special choice of chart is implied. -/
structure CompatibleTargetConnection (G : SmoothTargetMetric E) where
  gamma : E → E →L[ℝ] E →L[ℝ] E
  metricCompatible : ∀ z u p q,
    ⟪(fderiv ℝ G.lower z u) p,q⟫ =
      ⟪G.lower z (gamma z u p),q⟫ + ⟪G.lower z p,gamma z u q⟫

noncomputable def metricDirectional (G : SmoothTargetMetric E) (T : ℝ)
    (z p q u : E) : ℝ :=
  ⟪p,(fderiv ℝ G.raise z u) p⟫ + T^2 * ⟪q,(fderiv ℝ G.lower z u) q⟫

theorem metricDirectional_smul (G : SmoothTargetMetric E) (T : ℝ)
    (z p q u : E) (r : ℝ) :
    metricDirectional G T z p q (r • u) = r * metricDirectional G T z p q u := by
  have hsmul (c : ℝ) (L : E →L[ℝ] E) (x : E) : (c • L) x = c • L x := rfl
  simp only [metricDirectional,map_smul,hsmul,real_inner_smul_right]
  ring

theorem metricDirectional_connection (G : SmoothTargetMetric E) (C : CompatibleTargetConnection G)
    (T : ℝ) (z p q u : E) :
    metricDirectional G T z p q u =
      -2 * ⟪p,C.gamma z u (G.raise z p)⟫ +
        2*T^2 * ⟪G.lower z q,C.gamma z u q⟫ := by
  have hp : ⟪p,(fderiv ℝ G.raise z u) p⟫ =
      -(⟪(fderiv ℝ G.lower z u) (G.raise z p),G.raise z p⟫) := by
    rw [G.raise_derivative_inverse,inner_neg_right,← G.raise_symmetric,
      real_inner_comm ((fderiv ℝ G.lower z u) (G.raise z p)) (G.raise z p)]
  have hq : ⟪q,(fderiv ℝ G.lower z u) q⟫ =
      ⟪(fderiv ℝ G.lower z u) q,q⟫ :=
    real_inner_comm ((fderiv ℝ G.lower z u) q) q
  unfold metricDirectional
  rw [hp,hq,C.metricCompatible,C.metricCompatible,G.lower_symmetric z (C.gamma z u (G.raise z p)),
    G.lower_symmetric z (C.gamma z u q),G.lower_raise,
    real_inner_comm p (C.gamma z u (G.raise z p)),
    real_inner_comm (G.lower z q) (C.gamma z u q)]
  ring

noncomputable def metricRad (G : SmoothTargetMetric E) (T : ℝ) (z p q : E) : ℝ :=
  ⟪p,G.raise z p⟫ + T^2*⟪q,G.lower z q⟫

noncomputable def metricEnergy (G : SmoothTargetMetric E) (T : ℝ) (z p q : E) : ℝ :=
  Real.sqrt (metricRad G T z p q)

theorem metricEnergy_positive (G : SmoothTargetMetric E) (T : ℝ) (z p q : E)
    (h : 0 < metricRad G T z p q) : 0 < metricEnergy G T z p q := Real.sqrt_pos.2 h

theorem metricEnergy_eq_prior (G : SmoothTargetMetric E) (D : SAQG.Full.Dynamics.SheetPoint ℝ)
    (z p q : E) (hp : D.pNormSq = ⟪p,G.raise z p⟫)
    (hq : D.shell.zz = ⟪q,G.lower z q⟫) :
    metricEnergy G D.tension z p q = D.energy := by
  unfold metricEnergy metricRad
  rw [← hp,← hq,← D.energy_shell,Real.sqrt_sq_eq_abs,abs_of_pos D.future_energy]

theorem metricQuadratic_deriv (M : LocalTwoForm E)
    (hSym : ∀ z p q, ⟪M z p,q⟫ = ⟪p,M z q⟫)
    {z p : ℝ → E} {u v : E} {t : ℝ}
    (hM : DifferentiableAt ℝ M (z t)) (hz : HasDerivAt z u t) (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => ⟪p s,M (z s) (p s)⟫)
      (2*⟪M (z t) (p t),v⟫ + ⟪p t,(fderiv ℝ M (z t) u) (p t)⟫) t := by
  have hm : HasDerivAt (fun s => M (z s)) (fderiv ℝ M (z t) u) t :=
    hM.hasFDerivAt.comp_hasDerivAt t hz
  have hc : HasDerivAt (fun s => M (z s) (p s))
      ((fderiv ℝ M (z t) u) (p t)+M (z t) v) t := hm.clm_apply hp
  have h := HasDerivAt.inner ℝ hp hc
  convert h using 1
  rw [inner_add_right,← hSym (z t) (p t) v,real_inner_comm (M (z t) (p t)) v]
  ring

theorem metricEnergy_hasDerivAt (G : SmoothTargetMetric E) (T : ℝ)
    {z p q : ℝ → E} {u v w : E} {t : ℝ}
    (hz : HasDerivAt z u t) (hp : HasDerivAt p v t) (hq : HasDerivAt q w t)
    (hr : 0 < metricRad G T (z t) (p t) (q t)) :
    HasDerivAt (fun s => metricEnergy G T (z s) (p s) (q s))
      ((2*⟪G.raise (z t) (p t),v⟫+2*T^2*⟪G.lower (z t) (q t),w⟫+
        metricDirectional G T (z t) (p t) (q t) u)/(2*metricEnergy G T (z t) (p t) (q t))) t := by
  have hP := metricQuadratic_deriv G.raise G.raise_symmetric
    (G.raise_smooth.differentiable (by decide) (z t)) hz hp
  have hQ := metricQuadratic_deriv G.lower G.lower_symmetric
    (G.lower_smooth.differentiable (by decide) (z t)) hz hq
  have hR : HasDerivAt (fun s => metricRad G T (z s) (p s) (q s))
      ((2*⟪G.raise (z t) (p t),v⟫ + ⟪p t,(fderiv ℝ G.raise (z t) u) (p t)⟫) +
        T^2*(2*⟪G.lower (z t) (q t),w⟫ + ⟪q t,(fderiv ℝ G.lower (z t) u) (q t)⟫)) t :=
    HasDerivAt.add hP (HasDerivAt.const_mul (T^2) hQ)
  have hE : HasDerivAt (fun s => metricEnergy G T (z s) (p s) (q s))
      ((1/(2*metricEnergy G T (z t) (p t) (q t))) *
        ((2*⟪G.raise (z t) (p t),v⟫ + ⟪p t,(fderiv ℝ G.raise (z t) u) (p t)⟫) +
          T^2*(2*⟪G.lower (z t) (q t),w⟫ + ⟪q t,(fderiv ℝ G.lower (z t) u) (q t)⟫))) t :=
    (Real.hasDerivAt_sqrt hr.ne').comp t hR
  convert hE using 1
  unfold metricDirectional
  simp only [div_eq_mul_inv,one_mul]
  ring

noncomputable def metricJetDensity (G : SmoothTargetMetric E) (T : ℝ) (B : LocalTwoForm E)
    (base : E →L[ℝ] X) (N : X → ℝ) (z q pCan : E) : ℝ :=
  N (base z) * metricEnergy G T z (mechanicalMomentum B z q pCan) q

noncomputable def metricJetF (G : SmoothTargetMetric E) (T : ℝ) (B : LocalTwoForm E)
    (base : E →L[ℝ] X) (N : X → ℝ) (z q pCan : E) : E :=
  let p := mechanicalMomentum B z q pCan
  (N (base z)/metricEnergy G T z p q) • G.raise z p

noncomputable def metricJetK (G : SmoothTargetMetric E) (T : ℝ) (B : LocalTwoForm E)
    (base : E →L[ℝ] X) (N : X → ℝ) (z q pCan : E) : E :=
  let p := mechanicalMomentum B z q pCan
  (N (base z)*T^2/metricEnergy G T z p q) • G.lower z q + B z (metricJetF G T B base N z q pCan)

noncomputable def metricJetR (G : SmoothTargetMetric E) (T : ℝ) (B : LocalTwoForm E)
    (base : E →L[ℝ] X) (N : X → ℝ) (z q pCan u : E) : ℝ :=
  let p := mechanicalMomentum B z q pCan
  let e := metricEnergy G T z p q
  e * fderiv ℝ N (base z) (base u) +
    N (base z)/(2*e) * metricDirectional G T z p q u -
    ⟪metricJetF G T B base N z q pCan,(fderiv ℝ B z u) q⟫

noncomputable def metricJetVariation (G : SmoothTargetMetric E) (T : ℝ) (B : LocalTwoForm E)
    (base : E →L[ℝ] X) (N : X → ℝ) (z q pc u u' v : E) : ℝ :=
  metricJetR G T B base N z q pc u + ⟪metricJetF G T B base N z q pc,v⟫ +
    ⟪metricJetK G T B base N z q pc,u'⟫

theorem metricJetDensity_hasDerivAt (G : SmoothTargetMetric E) (T : ℝ) (B : LocalTwoForm E)
    (base : E →L[ℝ] X) (N : X → ℝ) (hskew : IsSkewPotential B)
    {z q pc : ℝ → E} {u u' v : E} {t : ℝ}
    (hB : DifferentiableAt ℝ B (z t)) (hN : DifferentiableAt ℝ N (base (z t)))
    (hz : HasDerivAt z u t) (hq : HasDerivAt q u' t) (hp : HasDerivAt pc v t)
    (hreg : 0 < metricRad G T (z t) (mechanicalMomentum B (z t) (q t) (pc t)) (q t)) :
    HasDerivAt (fun s => metricJetDensity G T B base N (z s) (q s) (pc s))
      (metricJetVariation G T B base N (z t) (q t) (pc t) u u' v) t := by
  have hB' : HasDerivAt (fun y => B (z y)) (fderiv ℝ B (z t) u) t :=
    hB.hasFDerivAt.comp_hasDerivAt t hz
  have hpc : HasDerivAt (fun s => mechanicalMomentum B (z s) (q s) (pc s))
      (v-((fderiv ℝ B (z t) u) (q t)+B (z t) u')) t :=
    HasDerivAt.sub hp (HasDerivAt.clm_apply hB' hq)
  have hE := metricEnergy_hasDerivAt G T hz hpc hq hreg
  have hN' : HasDerivAt (fun s => N (base (z s))) (fderiv ℝ N (base (z t)) (base u)) t :=
    hN.hasFDerivAt.comp_hasDerivAt t (base.hasFDerivAt.comp_hasDerivAt t hz)
  have hd := HasDerivAt.mul hN' hE
  unfold metricJetDensity metricJetVariation metricJetR metricJetK metricJetF
  convert hd using 1
  simp only [map_smul,inner_add_left,inner_add_right,inner_sub_right,real_inner_smul_left]
  rw [hskew (z t) (G.raise (z t) (mechanicalMomentum B (z t) (q t) (pc t))) u']
  field_simp [(metricEnergy_positive G T _ _ _ hreg).ne']
  <;> ring

end SAQG.Foundation.NormalCut
