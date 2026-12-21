import Gravity.Section27QuietArea
import Gravity.Section27ProductScreen

/-! Instantiation of the actual product-screen tensor on the real smooth
cap. This is the covariant cap metric, its genuine cofactor inverse,
their chart regularity, and the same area density as the measured
compact specimen. No equation for H is assumed or solved by defining
the chart. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
namespace SAQG.Full.Gravity.ProductScreen

def capAxis (i : SIndices) : ℝ×ℝ := if i=0 then capE₀ else capE₁

def concreteCapH (z : ℝ×ℝ) (i j : SIndices) : ℝ :=
  concreteCapMetric z (capAxis i) (capAxis j)

def capOtherAxis (i : SIndices) : SIndices := if i=0 then 1 else 0

def concreteCapHi (z : ℝ×ℝ) (i j : SIndices) : ℝ :=
  if i=j then concreteCapH z (capOtherAxis i) (capOtherAxis i) / concreteCapAreaDet z
  else -concreteCapH z i j / concreteCapAreaDet z

theorem actual_cartesian_cap_metric_symmetric (z v w : ℝ×ℝ) :
    concreteCapMetric z v w=concreteCapMetric z w v := by
  by_cases hz : cornerNormSq z=0
  · simp only [concreteCapMetric,hz,if_true,flatDot]
    ring
  · simp only [concreteCapMetric,hz,if_false]
    ring

theorem actual_concrete_cap_H_symmetric (z : ℝ×ℝ) (i j : SIndices) :
    concreteCapH z i j=concreteCapH z j i :=
  actual_cartesian_cap_metric_symmetric z _ _

theorem actual_concrete_cap_Hi_symmetric (z : ℝ×ℝ) (i j : SIndices) :
    concreteCapHi z i j=concreteCapHi z j i := by
  by_cases hij : i=j
  · subst j; rfl
  · simp only [concreteCapHi,hij,Ne.symm hij,if_false,actual_concrete_cap_H_symmetric z j i]

private theorem cap_tensor_det_positive (z : ℝ×ℝ) : 0<concreteCapAreaDet z :=
  Real.sqrt_pos.mp ((show (0:ℝ)<1/2 by norm_num).trans_le
    (actual_cartesian_cap_area_weight_bounds z).1)

private theorem area_det_coord_eq (z : ℝ×ℝ) :
    concreteCapAreaDet z=concreteCapH z 0 0*concreteCapH z 1 1-(concreteCapH z 0 1)^2 :=
  rfl

theorem actual_concrete_cap_cofactor_inverse (z : ℝ×ℝ) (i j : SIndices) :
    ∑ k,concreteCapH z i k*concreteCapHi z k j=if i=j then 1 else 0 := by
  have hd := (cap_tensor_det_positive z).ne'
  have hs := actual_concrete_cap_H_symmetric z 1 0
  have h00 : concreteCapHi z 0 0=concreteCapH z 1 1/concreteCapAreaDet z := rfl
  have h11 : concreteCapHi z 1 1=concreteCapH z 0 0/concreteCapAreaDet z := rfl
  have h01 : concreteCapHi z 0 1= -concreteCapH z 0 1/concreteCapAreaDet z := rfl
  have h10 : concreteCapHi z 1 0= -concreteCapH z 1 0/concreteCapAreaDet z := rfl
  have hF : ∀ l : SIndices, l=0 ∨ l=1 := by decide
  rcases hF i with rfl|rfl <;> rcases hF j with rfl|rfl
  all_goals simp only [Fin.sum_univ_two,h00,h11,h01,h10,hs,if_pos rfl,
      if_neg (by decide : (0:SIndices)≠1),if_neg (by decide : (1:SIndices)≠0)]
  all_goals field_simp [hd] <;>
    (try simp only [ite_true,ite_false]) <;> first | solve | ring | rw [area_det_coord_eq] <;> ring

theorem actual_concrete_cap_H_contDiff (i j : SIndices) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z=>concreteCapH z i j) := by
  have hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ×ℝ => (z,(capAxis i,capAxis j))) :=
    contDiff_id.prodMk contDiff_const
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : CapMetricInput=>concreteCapMetric q.1 q.2.1 q.2.2) :=
    actual_concrete_cap_cartesian_smooth
  exact hF.comp hA

theorem actual_concrete_cap_Hi_contDiff (i j : SIndices) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z=>concreteCapHi z i j) := by
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) concreteCapAreaDet := by
    change ContDiff ℝ _ (fun z=>concreteCapAreaDet z)
    simp only [area_det_coord_eq]
    exact ((actual_concrete_cap_H_contDiff 0 0).mul (actual_concrete_cap_H_contDiff 1 1)).sub
      ((actual_concrete_cap_H_contDiff 0 1).pow 2)
  have hp (z : ℝ×ℝ) : concreteCapAreaDet z≠0 := (cap_tensor_det_positive z).ne'
  by_cases h : i=j
  · simp only [concreteCapHi,h,if_true]
    exact (actual_concrete_cap_H_contDiff _ _).div hD hp
  · simp only [concreteCapHi,h,if_false]
    exact ((actual_concrete_cap_H_contDiff _ _).neg).div hD hp

private theorem actual_cap_line_contDiff (x : ℝ×ℝ) (d : SIndices) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (shiftScreen x d) := by
  have hF : ∀ l : SIndices, l=0 ∨ l=1 := by decide
  rcases hF d with rfl|rfl
  · change ContDiff ℝ _ (fun t : ℝ => (x.1+t,x.2))
    fun_prop
  · change ContDiff ℝ _ (fun t : ℝ => (x.1,x.2+t))
    fun_prop

theorem actual_height_C2_follows_from_joint_chart
    (H : ℝ→(ℝ×ℝ)→ℝ) (hH : ContDiff ℝ 2 (fun q : ℝ×(ℝ×ℝ)=>H q.1 q.2))
    (p : Point) (d : Indices) :
    ContDiff ℝ 2 (fun t=>H (shift p d t).u (shift p d t).xy) := by
  have hc : ContDiff ℝ 2 (fun t:ℝ=>((shift p d t).u,(shift p d t).xy)) := by
    fin_cases d <;> simp [shift,Fin.ext_iff,Point.xy] <;> fun_prop
  exact hH.comp hc

def actualConcreteCapFields
    (A : ℝ→ℝ) (A_pos : ∀ u,0<A u) (A_smooth : ContDiff ℝ 2 A)
    (H : ℝ→(ℝ×ℝ)→ℝ) (H_smooth : ContDiff ℝ 2 (fun q : ℝ×(ℝ×ℝ)=>H q.1 q.2)) : Fields where
  A := A
  A_pos := A_pos
  A_smooth := A_smooth
  H := H
  h := concreteCapH
  hi := concreteCapHi
  h_sym := actual_concrete_cap_H_symmetric
  hi_sym := actual_concrete_cap_Hi_symmetric
  inv_right := actual_concrete_cap_cofactor_inverse
  h_smooth := fun x d i j=>
    ((actual_concrete_cap_H_contDiff i j).comp (actual_cap_line_contDiff x d)).of_le (by simp)
  hi_smooth := fun x d i j=>
    ((actual_concrete_cap_Hi_contDiff i j).comp (actual_cap_line_contDiff x d)).of_le (by simp)
  H_smooth := actual_height_C2_follows_from_joint_chart H H_smooth

theorem actual_instantiated_cap_chart_area_density
    (A : ℝ→ℝ) (hA : ∀ u,0<A u) (hsA : ContDiff ℝ 2 A)
    (H : ℝ→(ℝ×ℝ)→ℝ) (hsH : ContDiff ℝ 2 (fun q : ℝ×(ℝ×ℝ)=>H q.1 q.2))
    (p : Point) :
    areaDensity (actualConcreteCapFields A hA hsA H hsH) p=concreteCapAreaWeight p.xy := by
  unfold areaDensity concreteCapAreaWeight detScreen
  change Real.sqrt (concreteCapH p.xy 0 0*concreteCapH p.xy 1 1-
    concreteCapH p.xy 0 1*concreteCapH p.xy 1 0) = _
  rw [actual_concrete_cap_H_symmetric p.xy 1 0,area_det_coord_eq,pow_two]

theorem actual_instantiated_cap_inverse_form
    (A : ℝ→ℝ) (hA : ∀ u,0<A u) (hsA : ContDiff ℝ 2 A)
    (H : ℝ→(ℝ×ℝ)→ℝ) (hsH : ContDiff ℝ 2 (fun q : ℝ×(ℝ×ℝ)=>H q.1 q.2))
    (z v : ℝ×ℝ) :
    let D := actualConcreteCapFields A hA hsA H hsH
    dirichletQuad (D.hi z 0 0) (D.hi z 0 1) (D.hi z 1 1) v.1 v.2 =
      dirichletQuad
        (concreteCapMetric z capE₁ capE₁/concreteCapAreaDet z)
        (-concreteCapMetric z capE₀ capE₁/concreteCapAreaDet z)
        (concreteCapMetric z capE₀ capE₀/concreteCapAreaDet z) v.1 v.2 := rfl

theorem actual_instantiated_cap_complete_tensor_equivalence
    (A : ℝ→ℝ) (hA : ∀ u,0<A u) (hsA : ContDiff ℝ 2 A)
    (H : ℝ→(ℝ×ℝ)→ℝ) (hsH : ContDiff ℝ 2 (fun q : ℝ×(ℝ×ℝ)=>H q.1 q.2))
    (F : ℝ) (P : Point→ℝ) (p : Point) :
    let D := actualConcreteCapFields A hA hsA H hsH
    let ρ := fun q=>2*F*quietGaussian D q
    (∀ i j, fieldEquation D F ρ P p i j) ↔
      -4*F*A p.u*deriv (deriv A) p.u-F*screenLaplacian D p=P p := by
  intro D ρ
  change (∀ i j, fieldEquation D F ρ P p i j) ↔
    -4*F*D.A p.u*accel D p-F*screenLaplacian D p=P p
  have hdet : 0<detScreen D p := by
    change 0<concreteCapH p.xy 0 0*concreteCapH p.xy 1 1-
      concreteCapH p.xy 0 1*concreteCapH p.xy 1 0
    rw [actual_concrete_cap_H_symmetric p.xy 1 0,←pow_two,←area_det_coord_eq]
    exact cap_tensor_det_positive _
  exact actual_smooth_quiet_screen_full_local_pulse D F ρ P p rfl hdet
    (fun i j=>(actual_concrete_cap_H_contDiff i j).of_le (by simp))
    (fun i j=>(actual_concrete_cap_Hi_contDiff i j).of_le (by simp))

#print axioms actual_concrete_cap_cofactor_inverse
#print axioms actual_concrete_cap_H_contDiff
#print axioms actual_concrete_cap_Hi_contDiff
#print axioms actual_height_C2_follows_from_joint_chart
#print axioms actual_instantiated_cap_chart_area_density
#print axioms actual_instantiated_cap_inverse_form
#print axioms actual_instantiated_cap_complete_tensor_equivalence
end SAQG.Full.Gravity.ProductScreen
