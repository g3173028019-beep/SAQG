import Release.AbelTranslation

/-! The second Källén factor can be extended without a pole by clamping
its denominator argument below the actual positive mass-product gap.
This extension changes neither measured branch on its physical cut. -/
namespace SAQG.Release.AbelAmplitude
open Set MeasureTheory
open scoped NNReal
noncomputable section
set_option maxHeartbeats 670000

def transverseFactor (d z : ℝ) : ℝ :=
  (Real.sqrt (max d z))⁻¹

theorem transverseFactor_bound (d z : ℝ) (hd : 0 < d) :
    |transverseFactor d z| ≤ (Real.sqrt d)⁻¹ := by
  rw [transverseFactor,abs_of_nonneg (by positivity)]
  exact inv_anti₀ (Real.sqrt_pos.mpr hd) (Real.sqrt_le_sqrt (le_max_left _ _))

theorem transverseFactor_lipschitz (d : ℝ) (hd : 0 < d) :
    ∃ L : ℝ≥0, LipschitzWith L (transverseFactor d) := by
  let r := Real.sqrt d
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  let C : ℝ≥0 := ⟨(r*r*(2*r))⁻¹,by positivity⟩
  refine ⟨C,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let u := Real.sqrt (max d x)
  let v := Real.sqrt (max d y)
  have hu : r ≤ u := Real.sqrt_le_sqrt (le_max_left _ _)
  have hv : r ≤ v := Real.sqrt_le_sqrt (le_max_left _ _)
  have hup : 0 < u := hr.trans_le hu
  have hvp : 0 < v := hr.trans_le hv
  have hEq : u⁻¹-v⁻¹ = (max d y-max d x)/(u*v*(u+v)) := by
    have hU : u^2 = max d x := Real.sq_sqrt (hd.le.trans (le_max_left _ _))
    have hV : v^2 = max d y := Real.sq_sqrt (hd.le.trans (le_max_left _ _))
    rw [← hU,← hV]
    field_simp [hup.ne',hvp.ne',(add_pos hup hvp).ne']
    ring
  have hmax : |max d y-max d x| ≤ |x-y| := by
    simpa [abs_sub_comm y x] using abs_max_sub_max_le_max d y d x
  have hden : r*r*(2*r) ≤ u*v*(u+v) := by
    gcongr
    linarith
  have hd' : 0 < r*r*(2*r) := by positivity
  simp only [Real.dist_eq,transverseFactor]
  change |u⁻¹-v⁻¹| ≤ (r*r*(2*r))⁻¹*|x-y|
  rw [hEq,abs_div,abs_of_nonneg (by positivity : 0 ≤ u*v*(u+v))]
  rw [← div_eq_inv_mul]
  exact div_le_div₀ (abs_nonneg _) hmax hd' hden

/-- The fixed-coordinate Abel integral is Lipschitz whenever the zero
extended opening amplitude is bounded/Lipschitz, and the extended
second threshold is Lipschitz. It is enough to prove these two real
ordinary bounds, not any hypothesis on the released density. -/
theorem fixed_abel_kallen_lipschitz (P B : ℝ → ℝ) (d a b R : ℝ)
    (hd : 0 < d) (KP KB : ℝ≥0) (PB : ℝ) (hP : LipschitzWith KP P)
    (hPbound : ∀ y, |P y| ≤ PB) (hB : LipschitzWith KB B) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (AbelTranslation.translatedAbel
        (fun s y => P y*transverseFactor d (s-B y)) R) (Icc a b) := by
  obtain ⟨L,hL⟩ := transverseFactor_lipschitz d hd
  have hPB : 0 ≤ PB := (abs_nonneg _).trans (hPbound 0)
  let m := (Real.sqrt d)⁻¹
  have hm : 0 ≤ m := by positivity
  let C : ℝ := (KP:ℝ)*m+PB*(L:ℝ)*(1+(KB:ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  apply AbelTranslation.translatedAbel_lipschitz _ _ _ _ C (PB*m) hC
  · intro s _
    have hG : Measurable (transverseFactor d) := hL.continuous.measurable
    exact (hP.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
      (hG.comp (measurable_const.sub
        (hB.continuous.measurable.comp (measurable_const.sub measurable_id))))
  · intro s _ h _
    rw [abs_mul]
    exact mul_le_mul (hPbound (s-h)) (transverseFactor_bound d (s-B (s-h)) hd)
      (abs_nonneg _) hPB
  · intro s _ t _ h _
    let y := s-h
    let z := t-h
    let q := s-B y
    let v := t-B z
    let G := transverseFactor d
    have hyz : |y-z| = |s-t| := by congr 1; unfold y z; ring
    have hP' : |P y-P z| ≤ (KP:ℝ)*|s-t| := by
      simpa only [Real.dist_eq,hyz] using hP.dist_le_mul y z
    have hB' : |B y-B z| ≤ (KB:ℝ)*|s-t| := by
      simpa only [Real.dist_eq,hyz] using hB.dist_le_mul y z
    have hqv : |q-v| ≤ (1+(KB:ℝ))*|s-t| := by
      have he : q-v = (s-t)-(B y-B z) := by unfold q v; ring
      rw [he]
      have hTr : |(s-t)-(B y-B z)| ≤ |s-t|+|B y-B z| := by
        rw [sub_eq_add_neg]
        simpa only [abs_neg] using abs_add_le (s-t) (-(B y-B z))
      linarith
    have hG' : |G q-G v| ≤ (L:ℝ)*((1+(KB:ℝ))*|s-t|) :=
      (show |G q-G v| ≤ (L:ℝ)*|q-v| by
        simpa only [Real.dist_eq] using hL.dist_le_mul q v).trans
        (mul_le_mul_of_nonneg_left hqv (by positivity))
    change |P y*G q-P z*G v| ≤ C*|s-t|
    rw [show P y*G q-P z*G v = (P y-P z)*G q+P z*(G q-G v) by ring]
    calc
      _ ≤ |P y-P z| * |G q| + |P z| * |G q-G v| := by
        simpa only [abs_mul] using abs_add_le ((P y-P z)*G q) (P z*(G q-G v))
      _ ≤ ((KP:ℝ)*|s-t|)*m+PB*((L:ℝ)*((1+(KB:ℝ))*|s-t|)) := by
        exact add_le_add
          (mul_le_mul hP' (transverseFactor_bound d q hd) (abs_nonneg _) (by positivity))
          (mul_le_mul (hPbound z) hG' (abs_nonneg _) hPB)
      _ = _ := by unfold C; ring

#print axioms transverseFactor_lipschitz
#print axioms fixed_abel_kallen_lipschitz

end
end SAQG.Release.AbelAmplitude
