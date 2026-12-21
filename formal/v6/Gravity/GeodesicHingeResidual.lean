import Gravity.GeodesicRescaled

/-! The normalized geodesic/straight discrepancy from the rescaled geodesic
feeds the length-ray Taylor estimate, followed by multiplication by the
physical hinge area. The angular, shape and affine-cancellation estimates
remain explicit, independent inputs. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set MeasureTheory GeodesicBVP GeodesicParamJet
open scoped Interval
set_option linter.unusedSectionVars false
noncomputable section
variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def UniformChart.straightNormalizedEnergy (U : UniformChart P E) (p : P) : ℝ :=
  edgeEnergy (fun x => U.scaledMetric (p,x))
    (straight 0 (U.direction p)) (fun _ => U.direction p)

def UniformChart.straightPhysicalEnergy (U : UniformChart P E) (p : P) : ℝ :=
  edgeEnergy (fun x => U.g (p,x))
    (fun t => U.place p (straight 0 (U.direction p) t)) (fun _ => U.scale p • U.direction p)

def UniformChart.pathError (U : UniformChart P E) (p : P) : ℝ :=
  U.normalizedEnergy p - U.straightNormalizedEnergy p

theorem UniformChart.straightPhysicalEnergy_eq_scaled (U : UniformChart P E) (p : P) :
    U.straightPhysicalEnergy p = (U.scale p)^2 * U.straightNormalizedEnergy p := by
  unfold UniformChart.straightPhysicalEnergy UniformChart.straightNormalizedEnergy edgeEnergy
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  let B := U.scaledMetric (p, straight 0 (U.direction p) t)
  let s := U.scale p
  let v := U.direction p
  change B (s • v) (s • v) = s^2*B v v
  rw [B.map_smul]
  change s • (B v (s • v)) = _
  rw [(B v).map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Comparison area/defect work uses `r` for the normal-chart radius. The
metric derivative and Christoffel coefficient estimates below are dimensional
input bounds; none asserts a path discrepancy or a Regge residual. -/
structure MetricTubeBounds (U : UniformChart P E) (p : P) where
  M : ℝ
  Lg : ℝ
  κ : ℝ
  continuous_g : Continuous (fun x => U.g (p,x))
  symmetric_g : ∀ x, SymEdge (U.g (p,x))
  shape : U.A ≤ 1
  M_bound : ‖U.g (p,U.origin p)‖ ≤ M
  Lg_nonneg : 0 ≤ Lg
  κ_nonneg : 0 ≤ κ
  relative_small : |U.scale p| * κ ≤ 1
  Γ_bound : U.K*(U.A+U.R)^2 ≤ κ
  metric_bound : Lg*(U.A+U.R) ≤ κ
  metric_der_bound : Lg ≤ κ
  metric_lip : ∀ x y,
    ‖x-U.origin p‖ ≤ |U.scale p| * (U.A+U.R) →
    ‖y-U.origin p‖ ≤ |U.scale p| * (U.A+U.R) →
    ‖U.g (p,x)-U.g (p,y)‖ ≤ Lg*‖x-y‖

theorem UniformChart.pathError_bound (U : UniformChart P E) (p : P)
    (H : MetricTubeBounds U p) :
    |U.pathError p| ≤ (H.M+4)*|U.scale p|^2*H.κ^2 := by
  let D := U.tube p
  let a := |U.scale p|
  let base := U.g (p,U.origin p)
  let pert := fun x => U.scaledMetric (p,x)-base
  have hp (x : E) : SymEdge (pert x) := by
    intro u v
    change U.g (p,U.place p x) u v-base u v =
      U.g (p,U.place p x) v u-base v u
    rw [H.symmetric_g (U.place p x) u v, H.symmetric_g (U.origin p) u v]
  have cpos : Continuous (U.place p) := continuous_const.add (continuous_id.const_smul _)
  have cp : Continuous pert := by
    have htrans : LipschitzWith 1 (fun k : EdgeMetric E => k-base) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      have h : (x-base)-(y-base)=x-y := by
        ext u v
        change (x u v-base u v)-(y u v-base u v)=x u v-y u v
        ring
      rw [h]
    exact htrans.continuous.comp (H.continuous_g.comp cpos)
  let F := D.metricEdge base pert (H.symmetric_g _) hp cp
  have hcur (t : UnitParam) : F.curve t = D.pos D.fixed t := by
    change straight D.start D.e t+D.deviation t = _
    rw [D.pos_eq_fixed t]
    rfl
  have hCT (t : UnitParam) : ‖F.curve t‖ ≤ U.A+U.R := by
    rw [hcur]
    simpa [D, UniformChart.tube] using
      D.pos_bound _ ((D.ball_iff _).mp D.fixed.property) t
  have hST (t : UnitParam) : ‖straight D.start D.e t‖ ≤ U.A+U.R := by
    change ‖(0:E)+(t:ℝ) • U.direction p‖≤_
    rw [zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (U.direction_bound _)).trans
      (le_add_of_nonneg_right U.R_nonneg)
  have hacc (t : UnitParam) : ‖D.accel t‖≤a*H.κ := by
    let x := D.pos D.fixed t
    let v := D.vel D.fixed t
    let B := D.Γ x
    have hB : ‖B‖ ≤ a*U.K := by
      change ‖U.scale p • U.Γ (p,U.place p x)‖ ≤ _
      rw [connection_norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (U.coefficient_bound _ _ (U.place_bound p (by simpa [x, hcur t] using hCT t)))
        (abs_nonneg _)
    have hv : ‖v‖≤U.A+U.R := D.vel_bound _ ((D.ball_iff _).mp D.fixed.property) t
    change ‖-B v v‖≤_
    rw [norm_neg]
    calc
      _ ≤ ‖B‖*‖v‖*‖v‖ :=
        ((B v).le_opNorm v).trans (mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _))
      _ ≤ (a*U.K)*(U.A+U.R)*(U.A+U.R) := by
        have hx : 0≤a*U.K := mul_nonneg (abs_nonneg _) U.K_nonneg
        have hy : 0≤U.A+U.R := add_nonneg U.A_nonneg U.R_nonneg
        have hz : 0≤a*U.K*(U.A+U.R) := mul_nonneg hx hy
        gcongr
      _ = a*(U.K*(U.A+U.R)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H.Γ_bound (abs_nonneg _)
  have hdev (t : UnitParam) : ‖F.dδ t‖ ≤ a*H.κ ∧ ‖F.δ t‖ ≤ a*H.κ :=
    F.deviation_from_acceleration _ (mul_nonneg (abs_nonneg _) H.κ_nonneg)
      (extend D.accel) (fun q _ => greenVel_deriv _ _) (fun q hq => by
        have ht := hacc (⟨q,hq⟩ : UnitParam)
        change ‖extend D.accel (⟨q,hq⟩ : UnitParam)‖ ≤ _
        rwa [extend_apply]) t t.property
  have gLip (x y : E) (hx : ‖x‖≤U.A+U.R) (hy : ‖y‖≤U.A+U.R) :
      ‖U.scaledMetric (p,x)-U.scaledMetric (p,y)‖ ≤ H.Lg*a*‖x-y‖ := by
    have Hxy : U.place p x-U.place p y = U.scale p • (x-y) := by
      rw [UniformChart.place,UniformChart.place,smul_sub]
      abel
    unfold UniformChart.scaledMetric
    calc
      _ ≤ H.Lg*‖U.place p x-U.place p y‖ :=
        H.metric_lip _ _ (U.place_bound p hx) (U.place_bound p hy)
      _ = _ := by rw [Hxy,norm_smul,Real.norm_eq_abs]; dsimp [a]; ring
  have hPB (t : UnitParam) : ‖pert (F.curve t)‖ ≤ a*H.κ := by
    have hb : base = U.scaledMetric (p,0) := by simp [base,UniformChart.scaledMetric,UniformChart.place]
    change ‖U.scaledMetric (p,F.curve t)-base‖≤_
    rw [hb]
    calc
      _ ≤ H.Lg*a*‖F.curve t-(0:E)‖ :=
        gLip _ _ (hCT t) (by simpa using add_nonneg U.A_nonneg U.R_nonneg)
      _ ≤ a*(H.Lg*(U.A+U.R)) := by
        rw [sub_zero,←mul_assoc a, mul_comm a H.Lg]
        exact mul_le_mul_of_nonneg_left (hCT t) (mul_nonneg H.Lg_nonneg (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left H.metric_bound (abs_nonneg _)
  have hPL (t : UnitParam) :
      ‖pert (F.curve t)-pert (straight F.start F.e t)‖ ≤ 1^2*(a*H.κ)^2 := by
    have hD : F.curve t - straight F.start F.e t = F.δ t := by
      unfold GeodesicEdge.curve
      abel
    change ‖(U.scaledMetric (p,F.curve t)-base)-
      (U.scaledMetric (p,straight F.start F.e t)-base)‖ ≤ _
    have hDrop (x y : EdgeMetric E) : (x-base)-(y-base)=x-y := by
      ext u v
      change (x u v-base u v)-(y u v-base u v)=x u v-y u v
      ring
    rw [hDrop]
    calc
      _ ≤ H.Lg*a*‖F.curve t-straight F.start F.e t‖ := gLip _ _ (hCT t) (hST t)
      _ ≤ H.κ*a*(a*H.κ) := by
        rw [hD]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right H.metric_der_bound (abs_nonneg _))
          (hdev t).2 (norm_nonneg _) (mul_nonneg H.κ_nonneg (abs_nonneg _))
      _ = _ := by ring
  have hG : (fun x => F.base+F.pert x) = fun x => U.scaledMetric (p,x) := by
    funext x
    change base+(U.scaledMetric (p,x)-base) = _
    abel
  have hE := F.uniform_error 1 (a*H.κ) H.M (by norm_num)
    (mul_nonneg (abs_nonneg _) H.κ_nonneg) (by simpa [a] using H.relative_small)
    ((U.direction_bound p).trans H.shape) H.M_bound
    (fun t ht => by simpa using (hdev ⟨t,ht⟩).1)
    (fun t ht => by
      change ‖pert (F.curve t)‖≤1*(a*H.κ)
      rw [one_mul]
      exact hPB ⟨t,ht⟩)
    (fun t ht => hPL ⟨t,ht⟩)
  rw [hG] at hE
  have hR : (H.M+4)*(1:ℝ)^4*(a*H.κ)^2 = (H.M+4)*a^2*H.κ^2 := by ring
  rw [hR] at hE
  exact hE

/-- The geodesic substitution error in physical units is quartic in the edge
scale and quadratic in the coefficient bound. Taking `κ = C*r` gives the
manuscript's unnormalized `a⁴r²` order. -/
theorem UniformChart.physicalEnergy_error (U : UniformChart P E) (p : P)
    (H : MetricTubeBounds U p) :
    |U.physicalEnergy p-U.straightPhysicalEnergy p|≤(H.M+4)*|U.scale p|^4*H.κ^2 := by
  rw [U.physicalEnergy_eq_scaled, U.straightPhysicalEnergy_eq_scaled,←mul_sub,abs_mul]
  have h := U.pathError_bound p H
  unfold UniformChart.pathError at h
  calc
    _ ≤ |(U.scale p)^2| *((H.M+4)*|U.scale p|^2*H.κ^2) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by
      rw [abs_pow]
      ring

end
end SAQG.Sections.Gravity.GeodesicRescaled

namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set GeodesicBVP GeodesicParamJet
noncomputable section
variable {P E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def actualPathErrors (U : ι → UniformChart P E) (p : P) : ι → ℝ :=
  fun i => (U i).pathError p

theorem actualPathErrors_bound [Fintype ι] (U : ι → UniformChart P E) (p : P)
    (H : ∀ i, MetricTubeBounds (U i) p) (a r C M : ℝ)
    (hr : 0≤r) (hC : 0≤C) (hM : 0≤M)
    (hscale : ∀ i, |(U i).scale p|=a) (hmetric : ∀ i, (H i).M≤M)
    (hκ : ∀ i, (H i).κ≤C*r) :
    ‖actualPathErrors U p‖ ≤ ((M+4)*C^2)*a^2*r^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hb := (U i).pathError_bound p (H i)
  rw [hscale i] at hb
  have h2 : (H i).κ^2≤(C*r)^2 := by
    have hp := (H i).κ_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr (hκ i)) (show 0≤C*r+(H i).κ by positivity)]
  calc
    _ ≤ ((H i).M+4)*a^2*(H i).κ^2 := hb
    _ ≤ (M+4)*a^2*(C*r)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add (hmetric i) (le_rfl : (4:ℝ)≤4)) (sq_nonneg _))
        h2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- A finite hinge's weighted action residual with path data from the actual
constructed geodesics. The dropped hypotheses are precisely the abstract
geodesic discrepancy bounds; the angle Taylor ray, its affine-annihilation
laws, and area/shape bounds remain to be justified for a general mesh star. -/
theorem actual_weighted_hinge_residual [Fintype ι] (U : ι → UniformChart P E) (p : P)
    (H : ∀ i, MetricTubeBounds (U i) p) (a r C M B S Garea A Aflat W V φ : ℝ)
    (defect : ℝ → ℝ) (aPart rem : ι → ℝ) (L Lflat : (ι → ℝ) →L[ℝ] ℝ)
    (h₀ : 0≤a ∧ 0≤r ∧ 0≤C ∧ 0≤M ∧ 0≤B ∧ 0≤S ∧ 0≤Garea ∧ 0≤W ∧ 0≤V)
    (hscale : ∀ i, |(U i).scale p|=a) (hmetric : ∀ i, (H i).M≤M)
    (hκ : ∀ i, (H i).κ≤C*r)
    (constantBranch : defect 0=0)
    (fromLengthRay : iteratedDeriv 1 defect 0 = L (aPart+rem+actualPathErrors U p))
    (affineCancellation : L aPart=0 ∧ Lflat aPart=0)
    (lipschitz : ‖L-Lflat‖≤S*r^2) (jetRem : ‖rem‖≤B*a^2)
    (smooth : ContDiff ℝ 2 defect)
    (curvatureRay : ∀ s ∈ Icc (0:ℝ) 1, |iteratedDeriv 2 defect s|≤B*(a*r)^2)
    (areaSize : |A|≤W*a^2) (areaChange : |A-Aflat|≤Garea*a^2*r^2)
    (flatDefect : |Lflat (aPart+rem)|≤V*a^2) (testBound : |φ|≤W) :
    |2*φ*(A*defect 1)-2*φ*(Aflat*Lflat (aPart+rem))| ≤
      (2*W*(W*(B/2+‖L‖*((M+4)*C^2)+S*B)+Garea*V))*a^4*r^2 := by
  obtain ⟨ha,hr,hC,hM,hB,hS,hGa,hW,hV⟩ := h₀
  let G := (M+4)*C^2
  have hG : 0≤G := by dsimp [G]; positivity
  have hgeo := actualPathErrors_bound U p H a r C M hr hC hM hscale hmetric hκ
  have hangle := nonlinear_defect_transfer defect a r B G S aPart rem (actualPathErrors U p)
    L Lflat ⟨ha,hr,hB,hG,hS⟩ constantBranch fromLengthRay affineCancellation lipschitz hgeo
    jetRem smooth curvatureRay
  have hangleCoef : 0≤B/2+‖L‖*G+S*B := by positivity
  exact weighted_hinge_error A Aflat (defect 1) (Lflat (aPart+rem)) φ a r
    (B/2+‖L‖*G+S*B) Garea W V W ⟨ha,hr,hangleCoef,hGa,hW,hV,hW⟩
    areaSize areaChange hangle flatDefect testBound

end
end SAQG.Sections.Gravity.GeodesicRescaled
