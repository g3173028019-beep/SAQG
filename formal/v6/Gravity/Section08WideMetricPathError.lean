import Gravity.GeodesicHingeResidual

/-! §8.3 fixed-chart geodesic energy remainder for bounded normalized
shape, not just the closed unit ball. We keep the original physical
scale and use an enlarged radius solely in the algebraic energy estimate. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set MeasureTheory GeodesicBVP GeodesicParamJet
open scoped Interval
set_option linter.unusedSectionVars false
noncomputable section
variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Direct physical metric tube controls with arbitrary bounded normalized
shape: in particular, a strict parameter neighborhood of a unit direction is
allowed. All metric and BVP bounds are in their original units. -/
structure WideMetricTubeBounds (U : UniformChart P E) (p : P) where
  M : ℝ
  Lg : ℝ
  κ : ℝ
  continuous_g : Continuous (fun x => U.g (p,x))
  symmetric_g : ∀ x, SymEdge (U.g (p,x))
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

theorem UniformChart.widePathError_bound (U : UniformChart P E) (p : P)
    (H : WideMetricTubeBounds U p) :
    |U.pathError p| ≤ (H.M+4)*(max 1 U.A)^2*|U.scale p|^2*H.κ^2 := by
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
  let C := max 1 U.A
  have hC : 1≤C := le_max_left _ _
  have hCpos : 0<C := lt_of_lt_of_le zero_lt_one hC
  let k := a*H.κ/C
  have hk : 0≤k := div_nonneg (mul_nonneg (abs_nonneg _) H.κ_nonneg) hCpos.le
  have hkA : C*k=a*H.κ := by
    dsimp [k]
    field_simp
  have hkB : C^2*k=C*(a*H.κ) := by
    rw [pow_two,mul_assoc,hkA]
  have hkC : C^2*k^2=(a*H.κ)^2 := by
    rw [←mul_pow,hkA]
  have hE := F.uniform_error C k H.M hCpos.le hk
    (by rw [hkA]; exact H.relative_small)
    ((U.direction_bound p).trans (le_max_right _ _)) H.M_bound
    (fun t ht => by
      rw [hkB]
      have hV := (hdev ⟨t,ht⟩).1
      exact hV.trans (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) H.κ_nonneg) hC))
    (fun t ht => by rw [hkA]; exact hPB ⟨t,ht⟩)
    (fun t ht => by
      rw [hkC]
      change ‖pert (F.curve t)-pert (straight F.start F.e t)‖≤(a*H.κ)^2
      simpa only [one_pow,one_mul] using hPL ⟨t,ht⟩)
  rw [hG] at hE
  have hR : (H.M+4)*C^4*k^2=(H.M+4)*C^2*a^2*H.κ^2 := by
    calc
      _ = (H.M+4)*C^2*(C^2*k^2) := by ring
      _ = _ := by rw [hkC]; ring
  rw [hR] at hE
  exact hE

theorem UniformChart.widePhysicalEnergy_error (U : UniformChart P E) (p : P)
    (H : WideMetricTubeBounds U p) :
    |U.physicalEnergy p-U.straightPhysicalEnergy p| ≤
      (H.M+4)*(max 1 U.A)^2*|U.scale p|^4*H.κ^2 := by
  rw [U.physicalEnergy_eq_scaled,U.straightPhysicalEnergy_eq_scaled,←mul_sub,abs_mul]
  have h := U.widePathError_bound p H
  unfold UniformChart.pathError at h
  calc
    _ ≤ |(U.scale p)^2| *((H.M+4)*(max 1 U.A)^2*|U.scale p|^2*H.κ^2) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by rw [abs_pow]; ring

#print axioms UniformChart.widePathError_bound
#print axioms UniformChart.widePhysicalEnergy_error
end
end SAQG.Sections.Gravity.GeodesicRescaled
