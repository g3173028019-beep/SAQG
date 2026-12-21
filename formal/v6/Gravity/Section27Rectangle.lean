import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! RECOVERY DRAFT. Original rectangle-to-roof statements and source
are retained; the topological roof-to-round second step is reconstructed.
This file is not an exact SHA match or a fresh Lean receipt. -/
noncomputable section
set_option autoImplicit false
open Topology Set
namespace SAQG.Full.Gravity.ProductScreen

abbrev Rect (a b : ℝ) := Icc (-a) a × Icc (-b) b
abbrev RoofCoord := ℝ × (ℝ × ℝ)

def boxRadius (x y : ℝ) : ℝ := max |x| |y|

def rectRadius (a b : ℝ) (p : Rect a b) : ℝ :=
  boxRadius (p.1.val/a) (p.2.val/b)

def roofNorm (z : RoofCoord) : ℝ :=
  boxRadius z.1 z.2.1+|z.2.2|

def roundNormSq (z : RoofCoord) : ℝ := z.1^2+z.2.1^2+z.2.2^2

abbrev RoofSphere := {z : RoofCoord // roofNorm z=1}
abbrev RoundSphere := {z : RoofCoord // roundNormSq z=1}

theorem rect_radius_le_one {a b : ℝ} (ha : 0<a) (hb : 0<b) (p : Rect a b) :
    rectRadius a b p≤1 := by
  unfold rectRadius boxRadius
  apply max_le
  · rw [abs_div,abs_of_pos ha]
    exact (div_le_one ha).2 (abs_le.mpr p.1.property)
  · rw [abs_div,abs_of_pos hb]
    exact (div_le_one hb).2 (abs_le.mpr p.2.property)

def rectangleSeam (a b : ℝ) : Setoid (Bool×Rect a b) where
  r p q := p.2=q.2 ∧ (p.1=q.1 ∨ rectRadius a b p.2=1)
  iseqv := by
    constructor
    · intro p; exact ⟨rfl,Or.inl rfl⟩
    · intro p q h
      refine ⟨h.1.symm,?_⟩
      rcases h.2 with he|hr
      · exact Or.inl he.symm
      · exact Or.inr (h.1 ▸ hr)
    · intro p q r h k
      refine ⟨h.1.trans k.1,?_⟩
      rcases h.2 with hp|hp
      · rcases k.2 with hq|hq
        · exact Or.inl (hp.trans hq)
        · exact Or.inr (h.1.symm ▸ hq)
      · exact Or.inr hp

abbrev DoubleRect (a b : ℝ) := Quotient (rectangleSeam a b)

def sheetSign (s : Bool) : ℝ := if s then 1 else -1

theorem sheet_sign_abs (s : Bool) : |sheetSign s|=1 := by
  cases s <;> norm_num [sheetSign]

def rawRoof {a b : ℝ} (p : Bool×Rect a b) : RoofCoord :=
  (p.2.1.val/a,(p.2.2.val/b,sheetSign p.1*(1-rectRadius a b p.2)))

theorem raw_roof_norm {a b : ℝ} (ha : 0<a) (hb : 0<b) (p : Bool×Rect a b) :
    roofNorm (rawRoof p)=1 := by
  have h := rect_radius_le_one ha hb p.2
  change rectRadius a b p.2+|sheetSign p.1*(1-rectRadius a b p.2)|=1
  rw [abs_mul,sheet_sign_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

def raiseRoof {a b : ℝ} (ha : 0<a) (hb : 0<b) (p : Bool×Rect a b) : RoofSphere :=
  ⟨rawRoof p,raw_roof_norm ha hb p⟩

theorem double_roof_descends {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (p q : Bool×Rect a b) (h : (rectangleSeam a b).r p q) :
    raiseRoof ha hb p=raiseRoof ha hb q := by
  rcases p with ⟨s,p⟩; rcases q with ⟨t,q⟩
  rcases h with ⟨hp,hs⟩
  change p=q at hp
  subst q
  rcases hs with h|h
  · change s=t at h
    subst t
    rfl
  · change rectRadius a b p=1 at h
    apply Subtype.ext
    simp [raiseRoof,rawRoof,h]

def doubleToRoof {a b : ℝ} (ha : 0<a) (hb : 0<b) : DoubleRect a b→RoofSphere :=
  Quotient.lift (raiseRoof ha hb) (double_roof_descends ha hb)

theorem double_to_roof_injective {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Function.Injective (doubleToRoof ha hb) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro ⟨s,p⟩ ⟨t,q⟩ h
  change raiseRoof ha hb (s,p)=raiseRoof ha hb (t,q) at h
  have hh := congrArg Subtype.val h
  have hx : p.1.val/a=q.1.val/a := congrArg Prod.fst hh
  have hy : p.2.val/b=q.2.val/b := congrArg (fun z : RoofCoord => z.2.1) hh
  have hp : p=q := by
    apply Prod.ext
    · apply Subtype.ext
      exact (div_left_inj₀ ha.ne').mp hx
    · apply Subtype.ext
      exact (div_left_inj₀ hb.ne').mp hy
  subst q
  apply Quotient.sound
  refine ⟨rfl,?_⟩
  have hz : sheetSign s*(1-rectRadius a b p)=sheetSign t*(1-rectRadius a b p) :=
    congrArg (fun z : RoofCoord => z.2.2) hh
  change s=t ∨ rectRadius a b p=1
  cases s <;> cases t <;> simp_all [sheetSign] <;> linarith

theorem double_to_roof_surjective {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Function.Surjective (doubleToRoof ha hb) := by
  rintro ⟨⟨x,y,z⟩,h⟩
  change boxRadius x y+|z|=1 at h
  have hR : boxRadius x y≤1 := by linarith [abs_nonneg z]
  have hx : |x|≤1 := (le_max_left _ _).trans hR
  have hy : |y|≤1 := (le_max_right _ _).trans hR
  let p : Rect a b := (⟨a*x,by have hx' := abs_le.mp hx; constructor <;> nlinarith⟩,
    ⟨b*y,by have hy' := abs_le.mp hy; constructor <;> nlinarith⟩)
  have hp₁ : p.1.val/a=x := by dsimp [p]; field_simp [ha.ne']
  have hp₂ : p.2.val/b=y := by dsimp [p]; field_simp [hb.ne']
  have hr : rectRadius a b p=boxRadius x y := by rw [rectRadius,hp₁,hp₂]
  refine ⟨Quotient.mk _ (decide (0≤z),p),?_⟩
  apply Subtype.ext
  change (p.1.val/a,(p.2.val/b,sheetSign (decide (0≤z))*(1-rectRadius a b p)))=(x,(y,z))
  rw [hp₁,hp₂,hr]
  by_cases hz : 0≤z
  · have hh : 1-boxRadius x y=z := by
      rw [abs_of_nonneg hz] at h
      linarith
    simp [sheetSign,hz,hh]
  · have hh : 1-boxRadius x y= -z := by
      rw [abs_of_neg (lt_of_not_ge hz)] at h
      linarith
    simp [sheetSign,hz,hh]

theorem continuous_double_roof {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    Continuous (doubleToRoof ha hb) := by
  apply Continuous.quotient_lift
  apply Continuous.subtype_mk
  have ha' : Continuous (fun p : Bool×Rect a b=>p.2.1.val/a) :=
    ((continuous_subtype_val.comp continuous_fst).comp continuous_snd).div_const _
  have hb' : Continuous (fun p : Bool×Rect a b=>p.2.2.val/b) :=
    ((continuous_subtype_val.comp continuous_snd).comp continuous_snd).div_const _
  have hs : Continuous (fun p : Bool×Rect a b=>sheetSign p.1) :=
    (continuous_of_discreteTopology : Continuous sheetSign).comp continuous_fst
  have hr : Continuous (fun p : Bool×Rect a b=>rectRadius a b p.2) := ha'.abs.max hb'.abs
  exact ha'.prodMk (hb'.prodMk (hs.mul (continuous_const.sub hr)))

def actual_double_rectangle_roof_homeo {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    DoubleRect a b ≃ₜ RoofSphere := by
  letI : CompactSpace (Icc (-a) a) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (Icc (-b) b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let E := Equiv.ofBijective (doubleToRoof ha hb)
    ⟨double_to_roof_injective ha hb,double_to_roof_surjective ha hb⟩
  exact Continuous.homeoOfEquivCompactToT2 (f:=E) (continuous_double_roof ha hb)

def rawScale (c : ℝ) (z : RoofCoord) : RoofCoord :=
  (c*z.1,c*z.2.1,c*z.2.2)

theorem roof_norm_scale (c : ℝ) (z : RoofCoord) :
    roofNorm (rawScale c z)=(abs c)*roofNorm z := by
  unfold roofNorm boxRadius rawScale
  simp only [abs_mul]
  rcases le_total |z.1| |z.2.1| with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)),mul_add]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h (abs_nonneg _)),mul_add]

theorem round_norm_scale (c : ℝ) (z : RoofCoord) :
    roundNormSq (rawScale c z)=c^2*roundNormSq z := by
  simp [roundNormSq,rawScale]; ring

theorem roof_round_positive (z : RoofSphere) : 0<roundNormSq z.val := by
  by_contra h
  have hR : z.val.1^2+z.val.2.1^2+z.val.2.2^2≤0 := le_of_not_gt h
  have hx : z.val.1=0 := by
    by_contra he
    nlinarith only [hR,sq_pos_of_ne_zero he,sq_nonneg z.val.2.1,sq_nonneg z.val.2.2]
  have hy : z.val.2.1=0 := by
    by_contra he
    nlinarith only [hR,sq_nonneg z.val.1,sq_pos_of_ne_zero he,sq_nonneg z.val.2.2]
  have hz : z.val.2.2=0 := by
    by_contra he
    nlinarith only [hR,sq_nonneg z.val.1,sq_nonneg z.val.2.1,sq_pos_of_ne_zero he]
  have hp := z.property
  simp [roofNorm,boxRadius,hx,hy,hz] at hp

theorem round_roof_positive (z : RoundSphere) : 0<roofNorm z.val := by
  by_contra h
  have hn : max |z.val.1| |z.val.2.1|+|z.val.2.2|≤0 := le_of_not_gt h
  have hx : z.val.1=0 := abs_eq_zero.mp
    (le_antisymm (by linarith only [hn,le_max_left |z.val.1| |z.val.2.1|,abs_nonneg z.val.2.2])
      (abs_nonneg _))
  have hy : z.val.2.1=0 := abs_eq_zero.mp
    (le_antisymm (by linarith only [hn,le_max_right |z.val.1| |z.val.2.1|,abs_nonneg z.val.2.2])
      (abs_nonneg _))
  have hz : z.val.2.2=0 := abs_eq_zero.mp
    (le_antisymm (by linarith only [hn,le_max_left |z.val.1| |z.val.2.1|,abs_nonneg z.val.1])
      (abs_nonneg _))
  have hp := z.property
  simp [roundNormSq,hx,hy,hz] at hp

def roofToRound (z : RoofSphere) : RoundSphere :=
  ⟨rawScale (Real.sqrt (roundNormSq z.val))⁻¹ z.val,by
    rw [round_norm_scale,inv_pow,Real.sq_sqrt (roof_round_positive z).le]
    exact inv_mul_cancel₀ (roof_round_positive z).ne'⟩

def roundToRoof (z : RoundSphere) : RoofSphere :=
  ⟨rawScale (roofNorm z.val)⁻¹ z.val,by
    rw [roof_norm_scale,abs_of_nonneg (inv_nonneg.mpr (round_roof_positive z).le)]
    exact inv_mul_cancel₀ (round_roof_positive z).ne'⟩

theorem raw_scale_comp (a b : ℝ) (z : RoofCoord) :
    rawScale a (rawScale b z)=rawScale (a*b) z := by
  simp [rawScale,mul_assoc]

def roofRoundEquiv : RoofSphere ≃ RoundSphere where
  toFun := roofToRound
  invFun := roundToRoof
  left_inv := by
    intro z
    have hpos := Real.sqrt_pos.mpr (roof_round_positive z)
    apply Subtype.ext
    change rawScale (roofNorm (rawScale (Real.sqrt (roundNormSq z.val))⁻¹ z.val))⁻¹
      (rawScale (Real.sqrt (roundNormSq z.val))⁻¹ z.val)=z.val
    rw [roof_norm_scale,abs_of_nonneg (inv_nonneg.mpr hpos.le),z.property,mul_one,inv_inv,
      raw_scale_comp,mul_inv_cancel₀ hpos.ne']
    simp [rawScale]
  right_inv := by
    intro z
    have hpos := round_roof_positive z
    apply Subtype.ext
    change rawScale (Real.sqrt (roundNormSq (rawScale (roofNorm z.val)⁻¹ z.val)))⁻¹
      (rawScale (roofNorm z.val)⁻¹ z.val)=z.val
    rw [round_norm_scale,z.property,mul_one,Real.sqrt_sq (inv_nonneg.mpr hpos.le),inv_inv,
      raw_scale_comp,mul_inv_cancel₀ hpos.ne']
    simp [rawScale]

private theorem roof_norm_cont : Continuous roofNorm := by
  have hx : Continuous (Prod.fst : RoofCoord→ℝ) := continuous_fst
  have hy : Continuous (fun z : RoofCoord=>z.2.1) := continuous_fst.comp continuous_snd
  have hz : Continuous (fun z : RoofCoord=>z.2.2) := continuous_snd.comp continuous_snd
  exact (hx.abs.max hy.abs).add hz.abs

private theorem round_norm_sq_cont : Continuous roundNormSq := by
  have hx : Continuous (Prod.fst : RoofCoord→ℝ) := continuous_fst
  have hy : Continuous (fun z : RoofCoord=>z.2.1) := continuous_fst.comp continuous_snd
  have hz : Continuous (fun z : RoofCoord=>z.2.2) := continuous_snd.comp continuous_snd
  exact ((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)

private theorem continuous_raw_scale {X : Type} [TopologicalSpace X]
    {f : X→ℝ} {g : X→RoofCoord} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x=>rawScale (f x) (g x)) :=
  (hf.mul (continuous_fst.comp hg)).prodMk
    ((hf.mul (continuous_fst.comp (continuous_snd.comp hg))).prodMk
      (hf.mul (continuous_snd.comp (continuous_snd.comp hg))))

def actual_roof_sphere_homeo : RoofSphere ≃ₜ RoundSphere where
  toEquiv := roofRoundEquiv
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_raw_scale
      ((Real.continuous_sqrt.comp (round_norm_sq_cont.comp continuous_subtype_val)).inv₀
        (fun z=> (Real.sqrt_pos.mpr (roof_round_positive z)).ne')) continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_raw_scale ((roof_norm_cont.comp continuous_subtype_val).inv₀
      (fun z=> (round_roof_positive z).ne')) continuous_subtype_val

def original_double_rectangle_is_sphere {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    DoubleRect a b ≃ₜ RoundSphere :=
  (actual_double_rectangle_roof_homeo ha hb).trans actual_roof_sphere_homeo

theorem original_rectangle_edge_and_vertex_angles :
    (Real.pi/2+Real.pi/2=Real.pi) ∧ Real.pi+Real.pi=2*Real.pi := by
  constructor <;> ring

#print axioms actual_double_rectangle_roof_homeo
#print axioms original_double_rectangle_is_sphere
#print axioms original_rectangle_edge_and_vertex_angles
end SAQG.Full.Gravity.ProductScreen
