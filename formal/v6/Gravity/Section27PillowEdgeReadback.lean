import Gravity.Section27PillowExteriorReadback

/-! A signed affine lift through a safe native straight edge. Neither
side is treated as an independent Neumann edge: the same affine
coordinate crosses both true sheets and has one value at the weld. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open SAQG.Full.Gravity.ProductScreen.EdgeChart
open Complex Function Set
noncomputable section
set_option maxHeartbeats 1250000

def pillowEdgePlane (axis side : Bool) (z : ℝ×ℝ) : Plane :=
  let a := (z.1+8)/32
  let b := pillowCornerCentreCoord side+sheetSign (!side)*z.2/32
  if axis then ![b,a] else ![a,b]

private theorem edge_abs (z : ℝ×ℝ) (Z : z∈physicalEdgeDiamond) : |z.1|<8 ∧ |z.2|<8 := by
  change |z.1|+|z.2|<8 at Z
  exact ⟨by linarith [abs_nonneg z.2],by linarith [abs_nonneg z.1]⟩

private theorem edge_normal_fold (side : Bool) (y : ℝ) (Y : |y|<8) :
    pillowFold (Circle.exp (2*Real.pi*(pillowCornerCentreCoord side+sheetSign (!side)*y/32)))=
      sheetSign side*(8-|y|) := by
  have V : |y/32|≤1/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)]
    linarith
  have R := pillow_axial_distance_near_origin (y/32) V
  unfold pillowAxialDistance at R
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<32)] at R
  cases side
  · simp [pillowCornerCentreCoord,sheetSign]
    linarith
  · simp only [pillowCornerCentreCoord,ite_true,Bool.not_true,sheetSign,Bool.false_eq_true,
      ite_false,neg_mul,one_mul]
    unfold pillowFold at R ⊢
    rw [show 2*Real.pi*((1/2:ℝ)+ -y/32)=Real.pi-2*Real.pi*(y/32) by ring,
      Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_pi_sub,Real.arccos_neg]
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re] at R
    have D : (16:ℝ)/Real.pi*Real.pi=16 := div_mul_cancel₀ _ Real.pi_ne_zero
    linarith

private theorem edge_normal_imag (side : Bool) (y : ℝ) :
    (Circle.exp (2*Real.pi*(pillowCornerCentreCoord side+sheetSign (!side)*y/32)):ℂ).im=
      Real.sin (2*Real.pi*(y/32)) := by
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  cases side
  · simp [pillowCornerCentreCoord,sheetSign]
  · simp only [pillowCornerCentreCoord,ite_true,Bool.not_true,sheetSign,Bool.false_eq_true,
      ite_false,neg_mul,one_mul]
    rw [show 2*Real.pi*((1/2:ℝ)+ -y/32)=Real.pi-2*Real.pi*(y/32) by ring,Real.sin_pi_sub]

private theorem edge_tangent_fold_pos (x : ℝ) (X : |x|<8) :
    let c := Circle.exp (2*Real.pi*((x+8)/32))
    pillowFold c=x ∧ 0<(c:ℂ).im := by
  have A := abs_lt.mp X
  have T : (x+8)/32∈Icc (0:ℝ) (1/2) := ⟨by linarith [A.1],by linarith [A.2]⟩
  dsimp
  constructor
  · rw [pillow_fold_on_front_arc _ T]
    ring
  · rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi
      (by
        have H : 0<(x+8)/32 := by linarith [A.1]
        exact mul_pos (by positivity) H)
      (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr A.2)])

private theorem edge_sin_branch (y : ℝ) (Y : |y|<8) :
    0≤Real.sin (2*Real.pi*(y/32)) ↔ 0≤y := by
  constructor
  · intro S
    by_contra! Q
    have By := (abs_lt.mp Y).1
    have P : Real.sin (2*Real.pi*(y/32))<0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt
        (by nlinarith [mul_neg_of_pos_of_neg Real.pi_pos Q])
        (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr By)])
    exact (not_lt_of_ge S) P
  · intro P
    have T : 0≤(16:ℝ)-y := by linarith [(abs_lt.mp Y).2]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [mul_nonneg Real.pi_pos.le T])

theorem actual_pillow_flat_edge_affine_readback (axis side : Bool) (z : ℝ×ℝ)
    (Z : z∈physicalEdgeDiamond) :
    pillowFlatTorusCover (wrap (pillowEdgePlane axis side z))=edgeIntoQuiet axis side z := by
  have ⟨X,Y⟩ := edge_abs z Z
  let a := Circle.exp (2*Real.pi*((z.1+8)/32))
  let b := Circle.exp (2*Real.pi*(pillowCornerCentreCoord side+sheetSign (!side)*z.2/32))
  have ⟨A,J⟩ := edge_tangent_fold_pos z.1 X
  have B := edge_normal_fold side z.2 Y
  have I := edge_normal_imag side z.2
  have A' : pillowFold a=z.1 := A
  have B' : pillowFold b=sheetSign side*(8-|z.2|) := B
  have M : 0≤pillowSideIndicator (a,b) ↔ 0≤z.2 := by
    change 0≤(a:ℂ).im*(b:ℂ).im ↔ _
    rw [mul_nonneg_iff_of_pos_left J,I,edge_sin_branch z.2 Y]
  have N : 0≤pillowSideIndicator (b,a) ↔ 0≤z.2 := by
    change 0≤(b:ℂ).im*(a:ℂ).im ↔ _
    rw [mul_comm]
    exact M
  have R (s : Bool) (S : 0≤sheetSign s*z.2) :
      pillowFlatPair (if axis then (b,a) else (a,b))=edgeNative axis side s z := by
    have P : sheetSign s*z.2=|z.2| := by
      cases s
      · have R : z.2≤0 := by simpa [sheetSign] using S
        simp [sheetSign,abs_of_nonpos R]
      · have R : 0≤z.2 := by simpa [sheetSign] using S
        simp [sheetSign,abs_of_nonneg R]
    cases axis <;> simp [axisSwap,pillowFlatPair,edgeNative,A',B',P]
  have E : pillowFlatTorusCover (wrap (pillowEdgePlane axis side z))=
      pillowFlatCircleCover (if axis then (b,a) else (a,b)) := by
    have J (u : ℝ) : AddCircle.toCircle (u : UnitAddCircle)=Circle.exp (2*Real.pi*u) := by
      rw [AddCircle.toCircle_apply_mk,div_one]
    cases axis
    · exact congrArg pillowFlatCircleCover (Prod.ext (J ((z.1+8)/32))
        (J (pillowCornerCentreCoord side+sheetSign (!side)*z.2/32)))
    · exact congrArg pillowFlatCircleCover (Prod.ext
        (J (pillowCornerCentreCoord side+sheetSign (!side)*z.2/32)) (J ((z.1+8)/32)))
  rw [E,pillowFlatCircleCover,edgeIntoQuiet]
  have K : 0≤pillowSideIndicator (if axis then (b,a) else (a,b)) ↔ 0≤z.2 := by
    cases axis
    · exact M
    · exact N
  by_cases D : 0≤z.2
  · rw [ite_eq_left D,ite_eq_left (K.2 D),R true (by simpa [sheetSign] using D)]
  · rw [ite_eq_right D,ite_eq_right (fun h=>D (K.1 h)),
      R false (by simpa [sheetSign] using (le_of_not_ge D))]

theorem actual_pillow_physical_edge_affine_readback (axis side : Bool) (z : ℝ×ℝ)
    (E : z∈safeEdgeDomain axis side) :
    actualPillowPhysicalCover (wrap (pillowEdgePlane axis side z))=edgeIntoQuiet axis side z := by
  have R := actual_pillow_flat_edge_affine_readback axis side z E.1
  rw [actual_pillow_exterior_unchanged_physical _ (R.symm ▸ E.2),R]

theorem actual_pillow_physical_edge_affine_outer (axis side : Bool) (z : ℝ×ℝ)
    (D : z∈physicalEdgeDiamond) (E : edgeIntoQuiet axis side z∈pillowOuterCollar) :
    actualPillowPhysicalCover (wrap (pillowEdgePlane axis side z))=edgeIntoQuiet axis side z := by
  have R := actual_pillow_flat_edge_affine_readback axis side z D
  rw [actual_pillow_collar_unchanged_physical _ (R.symm ▸ E),R]

#print axioms actual_pillow_flat_edge_affine_readback
#print axioms actual_pillow_physical_edge_affine_readback
#print axioms actual_pillow_physical_edge_affine_outer
end
end SAQG.Full.Gravity.ProductScreen

