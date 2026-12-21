import S09Mark

/-! At the quiet sheet, compute the actual decoder's response to a
time-velocity perturbation. The coordinate width is separate from the
angular offset. Projecting away this distinction would lose a factor two. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Sections.Gravity.MaterialGramProjection
variable (p : ChartParameters)

abbrev field (q : MovingInput) :=
  AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q

def form (q v w : MovingInput) := secondForm (movingLaboratory p) (movingU p) (movingInv p) v w q

def vel (q : MovingInput) : MovingInput →ₗ[ℝ] Tangent where
  toFun v := actualChartVelocity p q v
  map_add' a b := targetVelocity_add _ _ _ _ _ _
  map_smul' r a := by
    unfold actualChartVelocity targetVelocity lieRate directionalRate
    apply Prod.ext
    · funext k; exact map_smul _ r _
    · change movingInv p q * fderiv ℝ (movingU p) q (r • a) =
        r • (movingInv p q * fderiv ℝ (movingU p) q a)
      rw [map_smul,Matrix.mul_smul]

def formLin (q w : MovingInput) : MovingInput →ₗ[ℝ] Tangent where
  toFun v := form p q v w
  map_add' a b := by
    apply Prod.ext
    · funext k; exact map_add _ a b
    · simp only [form,secondForm,covariant,compactCovRate,lieRate,directionalRate,
        Prod.snd_add,map_add,Matrix.mul_add,Matrix.add_mul,bracket,smul_add,smul_sub]
      abel
  map_smul' r a := by
    apply Prod.ext
    · funext k; exact map_smul _ r _
    · change (form p q (r • a) w).2 = r • (form p q a w).2
      simp only [form,secondForm,covariant,compactCovRate,lieRate,directionalRate,
        map_smul,Matrix.mul_smul,Matrix.smul_mul,bracket,smul_add,smul_sub]
      rw [smul_comm (1/2:ℝ) r,smul_comm (1/2:ℝ) r]

theorem symmForm {q : MovingInput} (h : field p q) (u v : MovingInput) :
    form p q u v = form p q v u :=
  raised_connection_torsion_free h.lab h.compact h.inverse h.inverseOn u v

def liftLin (q : MovingInput) : Tangent →ₗ[ℝ] MovingInput :=
  offsetInclusion.comp ((Matrix.mulVecLin (offsetDecodedMatrix p q)⁻¹).comp tangentReadingLinear)

def Γ (z : MovingInput × MovingInput) := decodedConnectionCorrection p z.1 z.2

theorem gamma_expansion {q : MovingInput} (h : field p q) (v d : MovingInput) (r : ℝ) :
    Γ p (q,v+r • d) = Γ p (q,v) + r • ((2:ℝ) • liftLin p q (form p q d v)) +
      r^2 • Γ p (q,d) := by
  have e (x : MovingInput) :
      form p q (v+r • d) x = form p q v x + r • form p q d x := by
    change formLin p q x (v+r • d) = _
    rw [map_add,map_smul]
    rfl
  have h₂ : form p q (v+r • d) (v+r • d) =
      form p q v v + r • ((2:ℝ) • form p q d v) + r^2 • form p q d d := by
    rw [e _,symmForm p h v (v+r • d),symmForm p h d (v+r • d),
      e _,e _,symmForm p h v d,smul_add,smul_smul,sq,two_smul,smul_add]
    abel
  change liftLin p q (form p q (v+r • d) (v+r • d)) =
    liftLin p q (form p q v v) + r • ((2:ℝ) • liftLin p q (form p q d v)) +
      r^2 • liftLin p q (form p q d d)
  rw [h₂,map_add,map_add,map_smul,map_smul,map_smul]

theorem gamma_deriv {q : MovingInput} (h : field p q)
    (hD : (offsetDecodedMatrix p q).det ≠ 0) (v d : MovingInput) :
    fderiv ℝ (Γ p) (q,v) (0,d) = (2:ℝ) • liftLin p q (form p q d v) := by
  let a := (2:ℝ) • liftLin p q (form p q d v)
  have hd : HasDerivAt (fun r : ℝ => (q,v+r • d)) (0,d) 0 := by
    have H : HasDerivAt (fun r : ℝ => v + r • d) d 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add v
    exact (hasDerivAt_const _ q).prodMk H
  have hΓ : AnalyticAt ℝ (Γ p) (q,v) := analytic_decodedConnectionCorrection p q v h hD
  have F := hΓ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  have L : HasDerivAt (fun r : ℝ => Γ p (q,v) + r • a + r^2 • Γ p (q,d)) a 0 := by
    simpa only [id_eq,one_smul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,mul_zero,
      zero_mul,zero_smul,add_zero] using
      ((((hasDerivAt_id (0:ℝ)).smul_const a).const_add (Γ p (q,v))).fun_add
        (((hasDerivAt_id (0:ℝ)).fun_pow 2).smul_const (Γ p (q,d))))
  exact F.unique (L.congr_of_eventuallyEq (Eventually.of_forall (gamma_expansion p h v d)))

variable (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
include ha hab

theorem width_vel (x : Spacetime) (h : field p (x,0)) :
    vel p (x,0) width = actualCircularWidthNormal p (x,0) := by
  apply Prod.ext
  · change (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) width (x,0)).1=_
    rw [widthOffset,actual_quiet_lab_offset_tangent p x _ h]
    simp [quietLaboratoryRate,actualCircularWidthNormal,actualCircularArcPhase]
  · change movingInv p (x,0) * fderiv ℝ (movingU p) (x,0) width = 0
    rw [widthU p ha hab,Matrix.mul_zero]

theorem width_lift (x : Spacetime) (h : field p (x,0))
    (hD : (offsetDecodedMatrix p (x,0)).det ≠ 0) :
    liftLin p (x,0) (actualCircularWidthNormal p (x,0)) = width := by
  rw [← width_vel p ha hab x h, widthOffset]
  let u : FieldOffsets := Pi.single 2 1
  change offsetDirection ((offsetDecodedMatrix p (x,0))⁻¹ *ᵥ
    tangentReadings (offsetTangentLinear p (x,0) u)) = offsetDirection u
  rw [← offsetDecodedMatrix_eval,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD),
    Matrix.one_mulVec]

theorem gamma_width_lift (x : Spacetime) (h : field p (x,0))
    (hD : (offsetDecodedMatrix p (x,0)).det ≠ 0)
    (hp : AnalyticAt ℝ (actualCircularArcPhase p) (x,0)) (d : MovingInput) (hd : d.2 2=0) :
    liftLin p (x,0) (form p (x,0) d literalQuietTimeAxis) =
      (-(literalQuietArcRadius (x,0)*Real.sinh p.η*scalarPartial (actualCircularArcPhase p) d (x,0))) • width := by
  unfold form
  rw [original_actual_quiet_time_second_form_full_width p _ d ha hab h hp hd,
    map_smul,width_lift p ha hab x h hD]

#print axioms gamma_deriv
#print axioms gamma_width_lift
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
