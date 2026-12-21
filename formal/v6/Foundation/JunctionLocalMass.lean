import Foundation.JoinedNormalEdge

/-! The actual local junction rest-energy symbol from the common cut.
The position and momentum variations of the square root are genuine.
This local term does not supply the independent colour exchange or
the equations of extended junction matter. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def junctionMassRad (G : SmoothTargetMetric E) (M : E → ℝ) (z p : E) : ℝ :=
  ⟪p,G.raise z p⟫ + (M z)^2

noncomputable def junctionMassEnergy (G : SmoothTargetMetric E) (M : E → ℝ) (z p : E) : ℝ :=
  Real.sqrt (junctionMassRad G M z p)

noncomputable def junctionMassDensity (G : SmoothTargetMetric E) (M : E → ℝ)
    (b : E →L[ℝ] X) (N : SmoothLapse X) (z p : E) : ℝ :=
  N.field (b z) * junctionMassEnergy G M z p

noncomputable def junctionMassDirectional (G : SmoothTargetMetric E) (M : E → ℝ)
    (z p u : E) : ℝ :=
  ⟪p,(fderiv ℝ G.raise z u) p⟫ + 2*M z*(fderiv ℝ M z u)

theorem junctionMassDensity_hasDerivAt (G : SmoothTargetMetric E) (M : E → ℝ)
    (b : E →L[ℝ] X) (N : SmoothLapse X) {z p : ℝ → E} {u v : E} {t : ℝ}
    (hM : DifferentiableAt ℝ M (z t)) (hz : HasDerivAt z u t) (hp : HasDerivAt p v t)
    (hR : 0 < junctionMassRad G M (z t) (p t)) :
    HasDerivAt (fun s => junctionMassDensity G M b N (z s) (p s))
      ((junctionMassEnergy G M (z t) (p t)) * (fderiv ℝ N.field (b (z t)) (b u)) +
       (N.field (b (z t))) * ((2*⟪G.raise (z t) (p t),v⟫ +
          junctionMassDirectional G M (z t) (p t) u) / (2 * junctionMassEnergy G M (z t) (p t)))) t := by
  have hquad := metricQuadratic_deriv G.raise G.raise_symmetric
    (G.raise_smooth.differentiable (by decide) _) hz hp
  have hmass : HasDerivAt (fun s => M (z s)) (fderiv ℝ M (z t) u) t :=
    hM.hasFDerivAt.comp_hasDerivAt t hz
  have hmsq := hmass.pow 2
  simp only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at hmsq
  have hrad := hquad.add hmsq
  have he := (Real.hasDerivAt_sqrt hR.ne').comp t hrad
  have hLapse : HasDerivAt (fun s => N.field (b (z s))) (fderiv ℝ N.field (b (z t)) (b u)) t :=
    (N.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (b.hasFDerivAt.comp_hasDerivAt t hz)
  have h := hLapse.mul he
  unfold junctionMassDensity junctionMassDirectional junctionMassEnergy junctionMassRad
  convert h using 1
  · funext s
    rfl
  · simp only [Function.comp_apply,Pi.add_apply,Pi.pow_apply,junctionMassRad]
    ring

noncomputable def junctionMassVelocity (G : SmoothTargetMetric E) (M : E → ℝ) (z p : E) : E :=
  (junctionMassEnergy G M z p)⁻¹ • G.raise z p

noncomputable def junctionMassPosition (G : SmoothTargetMetric E) (M : E → ℝ)
    (b : E →L[ℝ] X) (N : SmoothLapse X) (z p u : E) : ℝ :=
  (junctionMassEnergy G M z p) * (fderiv ℝ N.field (b z) (b u)) +
    (N.field (b z)) * (junctionMassDirectional G M z p u / (2 * junctionMassEnergy G M z p))

/-- Antisymmetrizing the actual local normal bracket removes the
derivatives of the proper mass and of the inverse metric, since they
are multiplied by the *same* lapse product at the common junction.
What remains is exactly the argument derivative against the raised
momentum; the convention agrees with the bulk M ∂N − N ∂M formula. -/
theorem junctionMassBracket (G : SmoothTargetMetric E) (M : E → ℝ) (b : E →L[ℝ] X)
    (N L : SmoothLapse X) (z p : E) (hR : 0 < junctionMassRad G M z p) :
    junctionMassPosition G M b N z p (L.field (b z) • junctionMassVelocity G M z p) -
      junctionMassPosition G M b L z p (N.field (b z) • junctionMassVelocity G M z p) =
    L.field (b z) * (fderiv ℝ N.field (b z) (b (G.raise z p))) -
      N.field (b z) * (fderiv ℝ L.field (b z) (b (G.raise z p))) := by
  have hE : junctionMassEnergy G M z p ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have happly (r : ℝ) (L : E →L[ℝ] E) (v : E) : (r • L) v = r • (L v) := rfl
  simp only [junctionMassPosition,junctionMassVelocity,junctionMassDirectional,
    map_smul,happly,real_inner_smul_right,smul_eq_mul,div_eq_mul_inv]
  field_simp [hE]
  ring

/-- At a registered meeting, aligned base-projections make the same
lapse value multiply every real attached-end traction. This is not
asserted for distinct simultaneous projections at separated points. -/
theorem JoinedNormalRibbon.attachedTraction_factor_commonLapse {zJ : E}
    (D : JoinedNormalRibbon (X := X) zJ) (G : SmoothTargetMetric E) (N : SmoothLapse X)
    (xJ : X) (hBase : D.cut.base zJ = xJ) :
    D.attachedTraction G N = N.field xJ •
      ((if D.leftMeets then -metricKzero D.cut G D.left else 0) +
        (if D.rightMeets then metricKzero D.cut G D.right else 0)) := by
  unfold JoinedNormalRibbon.attachedTraction JoinedNormalRibbon.leftTraction
    JoinedNormalRibbon.rightTraction metricNormalK smear
  cases hL : D.leftMeets <;> cases hR : D.rightMeets <;>
    simp [hL,hR,D.leftRegistered,D.rightRegistered,hBase,smul_add,smul_neg]

theorem finiteJoinedNormal_actual_mass_variation {ι : Type*} [Fintype ι] {zJ : E}
    (D : ι → JoinedNormalRibbon (X := X) zJ) (G : SmoothTargetMetric E) (N : SmoothLapse X)
    (M : E → ℝ) (b : E →L[ℝ] X) (pJ w vJ : E) (u v : ι → ℝ → E)
    (hu : ∀ i, ContDiff ℝ 1 (u i)) (hv : ∀ i, Continuous (v i))
    (hm : ∀ i, (D i).matchesTest (u i) w)
    (hM : DifferentiableAt ℝ M zJ) (hR : 0 < junctionMassRad G M zJ pJ) :
    HasDerivAt (fun ε => (∑ i, metricEnergyFunctional (D i).cut G N (u i) (v i)
      (D i).left (D i).right ε) + junctionMassDensity G M b N (zJ+ε • w) (pJ+ε • vJ))
      ((∑ i, (D i).bulkVariation G N (u i) (v i)) +
        (⟪junctionAttachedTraction D G N,w⟫ +
          (junctionMassEnergy G M zJ pJ * fderiv ℝ N.field (b zJ) (b w) +
           N.field (b zJ) * ((2*⟪G.raise zJ pJ,vJ⟫+junctionMassDirectional G M zJ pJ w) /
             (2*junctionMassEnergy G M zJ pJ)))) +
        ∑ i, (D i).exteriorWork G N (u i)) 0 := by
  have hZ : HasDerivAt (fun ε : ℝ => zJ+ε • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add zJ
  have hP : HasDerivAt (fun ε : ℝ => pJ+ε • vJ) vJ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const vJ).const_add pJ
  have hM' : DifferentiableAt ℝ M (zJ + (0:ℝ) • w) := by simpa using hM
  have hR' : 0 < junctionMassRad G M (zJ+(0:ℝ) • w) (pJ+(0:ℝ) • vJ) := by simpa using hR
  have hJ := junctionMassDensity_hasDerivAt G M b N hM' hZ hP hR'
  simp only [zero_smul,add_zero] at hJ
  exact finiteJoinedNormal_full_variation D G N u v w hu hv hm _ _ hJ

end SAQG.Foundation.NormalCut
