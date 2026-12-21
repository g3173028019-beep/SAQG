import Quantum.MaterialTwelveRows

/-! §9 exact remaining compensated normal and thirteenth pointwise Cauchy
projection. The analytic right inverse and second-jet evolution are separate. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators ComplexConjugate
namespace SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 1400000

section Frame

def W (y : ℝ) : M3 := off (ju y) (-jv y)
def Zaxis (y : ℝ) : M3 := Rz (ju y) (jv y)
def Caxis (y : ℝ) : M3 := Rc (ju y) (jv y)

private theorem pair_neg_right (κ : ℝ) (X Y : M3) : pair κ X (-Y)=-pair κ X Y := by simp [pair]
private theorem pair_neg_left (κ : ℝ) (X Y : M3) : pair κ (-X) Y=-pair κ X Y := by simp [pair]
private theorem pair_sub_right (κ : ℝ) (X Y Z : M3) :
    pair κ X (Y-Z)=pair κ X Y-pair κ X Z := by rw [sub_eq_add_neg,pair_add_right,pair_neg_right,sub_eq_add_neg]
private theorem pair_sub_left (κ : ℝ) (X Y Z : M3) :
    pair κ (X-Y) Z=pair κ X Z-pair κ Y Z := by rw [sub_eq_add_neg,pair_add_left,pair_neg_left,sub_eq_add_neg]

private theorem normSq_off (κ : ℝ) (u v : ℂ) :
    normSq κ (off u v)=2*κ*(Complex.normSq u+Complex.normSq v) := by
  rw [normSq,off_pair,Complex.normSq_apply,Complex.normSq_apply]
  ring

private theorem normSq_smul (κ r : ℝ) (X : M3) :
    normSq κ (r • X)=r^2*normSq κ X := by
  unfold normSq
  rw [pair_smul_left,pair_smul_right]
  ring

private theorem W_norm (p : Reference) (h : SourceRange p) :
    normSq p.κ (W p.y)=p.d^2 := by
  obtain ⟨hu,hv⟩ := spinor_equal_norms p.y
  rw [W,normSq_off,Complex.normSq_neg,hu,hv,h.compact_radius]
  ring

private theorem Zaxis_norm (p : Reference) (h : SourceRange p) :
    normSq p.κ (Zaxis p.y)=p.d^2 := by
  obtain ⟨hu,hv⟩ := spinor_equal_norms p.y
  have hI : Complex.normSq Complex.I=1 := by simp [Complex.normSq_apply]
  rw [Zaxis,Rz,normSq_off,Complex.normSq_mul,Complex.normSq_mul,
    Complex.normSq_neg,hI,one_mul,one_mul,hu,hv,h.compact_radius]
  ring

private theorem W_Zaxis (p : Reference) : pair p.κ (W p.y) (Zaxis p.y)=0 := by
  rw [W,Zaxis,Rz,off_pair]
  simp [Complex.mul_im,Complex.mul_re]
  right
  ring

private theorem J_W (p : Reference) : pair p.κ (J p.y) (W p.y)=0 := by
  obtain ⟨hu,hv⟩ := spinor_equal_norms p.y
  rw [Complex.normSq_apply] at hu hv
  rw [W,actual_J_spinor,off_pair]
  simp only [Complex.neg_re,Complex.neg_im]
  linear_combination 2*p.κ*(hu-hv)

private theorem J_Zaxis (p : Reference) : pair p.κ (J p.y) (Zaxis p.y)=0 := by
  rw [actual_J_spinor,Zaxis]
  exact test_Rz_normal _ _ _

private theorem Caxis_W (p : Reference) : pair p.κ (Caxis p.y) (W p.y)=0 := by
  rw [Caxis,Rc,W,off_pair]
  simp [Complex.mul_im,Complex.mul_re]
  first | (right; ring) | (left; ring) | ring

private theorem Caxis_Zaxis (p : Reference) : pair p.κ (Caxis p.y) (Zaxis p.y)=0 := by
  obtain ⟨hu,hv⟩ := spinor_equal_norms p.y
  have he : pair p.κ (Caxis p.y) (Zaxis p.y) =
      2*p.κ*(Complex.normSq (ju p.y)-Complex.normSq (jv p.y)) := by
    rw [Caxis,Zaxis,Rc,Rz,off_pair]
    simp only [Complex.mul_im,Complex.mul_re,Complex.normSq_apply,Complex.I_re,Complex.I_im,
      Complex.neg_re,Complex.neg_im,zero_mul,mul_zero,one_mul,mul_one,sub_zero,zero_sub,zero_add,add_zero]
    ring
  rw [he,hu,hv,sub_self,mul_zero]

def zW (p : Reference) : ℝ := pair p.κ (bracket (Kz p.k p.θ) (J p.y)) (W p.y)
def zZ (p : Reference) : ℝ := pair p.κ (bracket (Kz p.k p.θ) (J p.y)) (Zaxis p.y)
def rawR0 (p : Reference) : M3 := zZ p • W p.y-zW p • Zaxis p.y
def R0 (p : Reference) : M3 := (1/Real.sqrt (normSq p.κ (rawR0 p))) • rawR0 p
attribute [local irreducible] zW zZ rawR0 R0

theorem rawR0_norm (p : Reference) (h : SourceRange p) :
    normSq p.κ (rawR0 p)=p.d^2*((zZ p)^2+(zW p)^2) := by
  have h0 := W_Zaxis p
  have h1 : pair p.κ (Zaxis p.y) (W p.y)=0 := (pair_symm _ _ _).trans h0
  have h2 : pair p.κ (W p.y) (W p.y)=p.d^2 := W_norm p h
  have h3 : pair p.κ (Zaxis p.y) (Zaxis p.y)=p.d^2 := Zaxis_norm p h
  simp only [rawR0,normSq,pair_sub_left,pair_sub_right,pair_smul_left,pair_smul_right,
    h0,h1,h2,h3,mul_zero,sub_zero,zero_sub]
  ring

theorem checked_zZ_ne_zero (p : Reference) (h : SourceRange p) : zZ p≠0 := by
  have hz : zZ p=3*p.κ*p.k*(1+Real.cos p.θ)/4 := by
    simpa only [zZ,Zaxis] using mixed_axial_value p.κ p.k p.θ p.y
  have hh := Real.cos_lt_cos_of_nonneg_of_le_pi h.θpos.le (le_rfl : Real.pi≤Real.pi) h.θπ
  rw [Real.cos_pi] at hh
  have hc : 0<1+Real.cos p.θ := by linarith
  rw [hz]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.κpos.ne') h.k_ne)
    hc.ne') (by norm_num)

theorem explicit_R0_geometry (p : Reference) (h : SourceRange p) :
    normSq p.κ (R0 p)=1 ∧ pair p.κ (J p.y) (R0 p)=0 ∧
    pair p.κ (bracket (Kz p.k p.θ) (J p.y)) (R0 p)=0 ∧
    pair p.κ (bracket (T0 p.κ) (J p.y)) (R0 p)=0 := by
  have hR : 0<normSq p.κ (rawR0 p) := by
    rw [rawR0_norm p h]
    have hne : zZ p≠0 := checked_zZ_ne_zero p h
    have hz := pow_pos (abs_pos.mpr hne) 2
    rw [sq_abs] at hz
    exact mul_pos (pow_pos h.dpos 2) (add_pos_of_pos_of_nonneg hz (sq_nonneg (zW p)))
  have hT : bracket (T0 p.κ) (J p.y)=centralRate p.κ • Caxis p.y := by
    rw [actual_J_spinor,comm_T0_off,Caxis]
  constructor
  · rw [R0,normSq_smul,div_pow,one_pow,Real.sq_sqrt hR.le]
    field_simp [hR.ne']
  refine ⟨?_,?_,?_⟩
  · simp [R0,rawR0,pair_smul_right,pair_sub_right,J_W,J_Zaxis]
  · rw [R0,rawR0,pair_smul_right,pair_sub_right,pair_smul_right,pair_smul_right]
    have hw : pair p.κ (bracket (Kz p.k p.θ) (J p.y)) (W p.y)=zW p := by unfold zW; rfl
    have hz : pair p.κ (bracket (Kz p.k p.θ) (J p.y)) (Zaxis p.y)=zZ p := by unfold zZ; rfl
    rw [hw,hz]
    ring
  · simp [R0,rawR0,hT,pair_smul_right,pair_smul_left,pair_sub_right,Caxis_W,Caxis_Zaxis]

private theorem off_linear_smul (r : ℝ) (X : M3) (h : Off X) : Off (r • X) := by
  intro i j hij
  simp [h i j hij]
private theorem off_sub (X Y : M3) (hX : Off X) (hY : Off Y) : Off (X-Y) := by
  intro i j hij
  simp [hX i j hij,hY i j hij]
private theorem W_off (y : ℝ) : Off (W y) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [W,off,lower] at *

theorem actual_R0_off (p : Reference) : Off (R0 p) := by
  unfold R0 rawR0
  have hw : Off (zZ p • W p.y) := off_linear_smul (zZ p) (W p.y) (W_off p.y)
  have hz : Off (zW p • Zaxis p.y) :=
    off_linear_smul (zW p) (Zaxis p.y) (test_Rz_off (ju p.y) (jv p.y))
  exact off_linear_smul _ _ (off_sub _ _ hw hz)

def untransport (y : ℝ) (R : M3) : M3 := Ad t3 R (-y)
def baseR0 (p : Reference) : M3 := untransport p.y (R0 p)

private theorem untransport_off (y : ℝ) (R : M3) (hr : Off R) : Off (untransport y R) := by
  unfold untransport Ad
  rw [t3,E_diagonal,E_diagonal]
  intro i j h
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,hr i j h]

theorem transported_base_R0 (p : Reference) : transported (baseR0 p) p.y=R0 p := by
  simp only [transported,baseR0,untransport,Ad,neg_neg,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E t3 p.y) (E t3 (-p.y)),E_cancel,Matrix.one_mul,
    Matrix.mul_one]

end Frame

section Control

def originA (p : Reference) : ℝ := actualA p.y p.κ (R0 p)
def compensatingB (p : Reference) : ℝ := originA p/B0 p
def compensatingf (p : Reference) : ℝ := -p.d*originA p/(B0 p)^2
attribute [local irreducible] originA compensatingB compensatingf

def addV (U V : MaterialTwelveRows.Vector) : MaterialTwelveRows.Vector :=
  ⟨U.time+V.time,U.longitudinal+V.longitudinal,U.radial+V.radial,U.azimuthal+V.azimuthal,
    U.arcNormal+V.arcNormal,U.compact+V.compact⟩

def smulV (a : ℝ) (V : MaterialTwelveRows.Vector) : MaterialTwelveRows.Vector :=
  ⟨a*V.time,a*V.longitudinal,a*V.radial,a*V.azimuthal,a*V.arcNormal,a • V.compact⟩

theorem target_add_right (κ : ℝ) (U V W : MaterialTwelveRows.Vector) :
    targetPair κ U (addV V W)=targetPair κ U V+targetPair κ U W := by
  simp only [targetPair,addV,pair_add_right]
  ring
theorem target_add_left (κ : ℝ) (U V W : MaterialTwelveRows.Vector) :
    targetPair κ (addV U V) W=targetPair κ U W+targetPair κ V W := by
  simp only [targetPair,addV,pair_add_left]
  ring
theorem target_smul_right (κ a : ℝ) (U V : MaterialTwelveRows.Vector) :
    targetPair κ U (smulV a V)=a*targetPair κ U V := by
  simp only [targetPair,smulV,pair_smul_right]
  ring
theorem target_smul_left (κ a : ℝ) (U V : MaterialTwelveRows.Vector) :
    targetPair κ (smulV a U) V=a*targetPair κ U V := by
  simp only [targetPair,smulV,pair_smul_left]
  ring
theorem target_symm (κ : ℝ) (U V : MaterialTwelveRows.Vector) :
    targetPair κ U V=targetPair κ V U := by
  simp only [targetPair]
  rw [pair_symm κ U.compact V.compact]
  ring

def H0 (p : Reference) : MaterialTwelveRows.Vector :=
  addV (meridianVector p (compensatingB p) (compensatingf p)) ⟨0,0,0,0,0,R0 p⟩

def H0Spatial (p : Reference) : Fin 6 → ℝ :=
  meridianColumn p (compensatingB p) (compensatingf p)+compactColumn p (baseR0 p)

theorem H0_actual_spatial_null (p : Reference) (h : SourceRange p) : H0Spatial p=0 := by
  obtain ⟨_,_,hz,ht⟩ := explicit_R0_geometry p h
  have ho : Off (baseR0 p) := untransport_off p.y (R0 p) (actual_R0_off p)
  have hx : pair p.κ (bracket (Kx p.κ p.k p.θ (shearRate p.a p.b)) (J p.y)) (R0 p)=0 := by
    rw [Kx,bracket_add,bracket_smul,bracket_smul,pair_add_left,pair_smul_left,pair_smul_left,
      ht,hz,mul_zero,mul_zero,add_zero]
  rw [H0Spatial,meridianColumn_eq p _ _ h.dpos h.radius,compactColumn_eq p _ h.dpos h.radius ho,
    transported_base_R0,hx,hz]
  have hB : B p.S0 p.d 0≠0 := (equator_positive_radius p.S0 p.d h.radius).ne'
  funext i
  fin_cases i <;> simp [Pi.add_apply,compensatingB,compensatingf,originA,actualA,B0] <;>
    field_simp [hB,h.dpos.ne'] <;> ring

private theorem tangentReads_add (p : Reference) (U V : MaterialTwelveRows.Vector) :
    tangentReads p (addV U V)=tangentReads p U+tangentReads p V := by
  funext i
  fin_cases i <;> simp [tangentReads,addV,pair_add_right] <;> ring
private theorem tangentReads_smul (p : Reference) (a : ℝ) (V : MaterialTwelveRows.Vector) :
    tangentReads p (smulV a V)=fun i=>a*tangentReads p V i := by
  funext i
  fin_cases i <;> simp [tangentReads,smulV,pair_smul_right] <;> ring

private theorem normalMeridianReads (p : Reference) (h : SourceRange p) (db df : ℝ) :
    tangentReads p (meridianVector p db df)=0 := by
  have hRows := actual_six_normal_tangent_rows p h
  have h0 : tangentReads p (meridianVector p 1 0)=0 := by
    funext i
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 6) ℝ => M i 0) hRows
    simpa [nativeNormalBasis] using hh
  have h1 : tangentReads p (meridianVector p 0 1)=0 := by
    funext i
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 6) ℝ => M i 1) hRows
    simpa [nativeNormalBasis] using hh
  have he : meridianVector p db df=addV (smulV db (meridianVector p 1 0))
      (smulV df (meridianVector p 0 1)) := by
    have heL : df*(-p.a*meridianFsRate)=-p.a*meridianFsRate*df := by ring
    have heT : df*(-meridianFsRate)=-meridianFsRate*df := by ring
    have heK : df*shearRate p.a p.b=shearRate p.a p.b*df := mul_comm _ _
    simp only [meridianVector,addV,smulV,smul_add,smul_smul,mul_zero,zero_mul,mul_one,add_zero,
      zero_add,zero_smul,smul_zero,heL,heT,heK]
  rw [he,tangentReads_add,tangentReads_smul,tangentReads_smul,h0,h1]
  funext i
  simp

private theorem offPairBlock (κ : ℝ) (R K : M3) (hR : Off R) (hK : Block K) :
    pair κ R K=0 := by rw [pair,trace_block_off _ _ hR hK]; simp

theorem H0_actual_tangent_null (p : Reference) (h : SourceRange p) : tangentReads p (H0 p)=0 := by
  have ⟨_,hj,_,_⟩ := explicit_R0_geometry p h
  have hKz : pair p.κ (Kz p.k p.θ) (R0 p)=0 := by
    rw [pair_symm]
    exact offPairBlock _ _ _ (actual_R0_off p) (EulerRight_block _ _ _ _ _)
  have hT0 : pair p.κ (T0 p.κ) (R0 p)=0 := by
    rw [pair_symm]
    exact offPairBlock _ _ _ (actual_R0_off p) (T0_block _)
  rw [H0,tangentReads_add,normalMeridianReads p h]
  funext i
  fin_cases i <;> simp [tangentReads,hKz,hT0,hj]

def H0actualMark (p : Reference) (ε : ℝ) : ℝ :=
  (B0 p+ε*compensatingB p)^2/2-(B0 p)^2/2-
    ε*compensatingf p*Real.sqrt (normSq p.κ (angular (baseR0 p) ε p.y))

def H0Q (p : Reference) : ℝ := p.S0^2*originA p/(B0 p)^2

private theorem B0_sq (p : Reference) (h : SourceRange p) : (B0 p)^2=p.S0^2-p.d^2 := by
  simpa [B0,B,S] using Real.sq_sqrt h.radius.le

/-- The angular factor is the exact middle-frame current of the off-block
insertion. Any shifted y-independent block factor conjugates it without
changing the real trace. The registered meridian f-value is ε δf. -/
theorem H0_actual_mark_derivative (p : Reference) (h : SourceRange p) :
    HasDerivAt (H0actualMark p) (H0Q p) 0 := by
  have hn := actual_angular_square_variation p.κ (baseR0 p) p.y
  change HasDerivAt (fun ε => normSq p.κ (angular (baseR0 p) ε p.y)) _ 0 at hn
  have hJ : normSq p.κ (angular (baseR0 p) 0 p.y)=p.d^2 := by
    rw [angular_at_zero,actual_J_norm,← h.compact_radius]
  have hlen := hn.sqrt (by rw [hJ]; exact pow_ne_zero _ h.dpos.ne')
  have hf := (hasDerivAt_id (0:ℝ)).mul_const (compensatingf p)
  have hprod := hf.fun_mul hlen
  have hrad := (((hasDerivAt_id (0:ℝ)).mul_const (compensatingB p)).const_add (B0 p)).fun_pow 2
  have hm := ((hrad.div_const 2).sub_const ((B0 p)^2/2)).fun_sub hprod
  have he : B0 p*compensatingB p-p.d*compensatingf p=H0Q p := by
    have hb : B0 p≠0 := (equator_positive_radius p.S0 p.d h.radius).ne'
    rw [H0Q,compensatingB,compensatingf]
    field_simp [hb]
    nlinarith only [congrArg (fun z : ℝ => originA p*z) (B0_sq p h)]
  change HasDerivAt (H0actualMark p) _ 0 at hm
  simp only [id_eq,mul_one,one_mul,zero_mul,mul_zero,add_zero,pow_one,hJ,Real.sqrt_sq h.dpos.le,
    show (2:ℕ)-1=1 by decide,Nat.cast_ofNat] at hm
  have he' : 2*B0 p*compensatingB p/2-compensatingf p*p.d=H0Q p := by
    rw [← he]
    ring
  rw [he'] at hm
  exact hm

theorem H0_P_zero (p : Reference) (y : ℝ) : polarP (B0 p) y (H0 p)=0 := by
  simp [literal_P_covector,H0,addV,meridianVector]

def E3 (p : Reference) : MaterialTwelveRows.Vector :=
  addV (H0 p) (smulV (-H0Q p) (phaseVector p))

def E3Spatial (p : Reference) : Fin 6 → ℝ :=
  H0Spatial p+fun i => (-H0Q p)*markSpatialColumns p 1 i

theorem E3_actual_tangent_spatial_null (p : Reference) (h : SourceRange p) :
    tangentReads p (E3 p)=0 ∧ E3Spatial p=0 := by
  have hR := actual_mark_normal_tangent_rows p h
  have hp : tangentReads p (phaseVector p)=0 := by
    funext i
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 2) ℝ => M i 1) hR
    simpa [markBasis] using hh
  constructor
  · funext i
    simp [E3,tangentReads_add,tangentReads_smul,H0_actual_tangent_null p h,hp]
  · funext i
    simp [E3Spatial,H0_actual_spatial_null p h,actual_mark_spatial_columns_zero p h]

def E3markFirst (p : Reference) (ε : ℝ) : ℝ :=
  H0actualMark p ε+sourceMarkVariation p 1 ((-H0Q p)*ε)

theorem E3_actual_registered_null (p : Reference) (h : SourceRange p) :
    (∀ y, polarP (B0 p) y (E3 p)=0) ∧ HasDerivAt (E3markFirst p) 0 0 := by
  constructor
  · intro y
    simp [literal_P_covector,E3,H0,addV,smulV,meridianVector,phaseVector]
  · have hphase : HasDerivAt (sourceMarkVariation p 1) 1 0 := by
      simpa only [sourceMarkVariation,Fin.isValue,Matrix.cons_val_one,Matrix.cons_val_zero,phaseScale]
        using normalized_mark_phase_derivative (B0 p) p.κ p.θ p.y p.d h.dpos h.κpos h.compact_radius
          h.θpos h.θπ
    have harg := (hasDerivAt_id (0:ℝ)).const_mul (-H0Q p)
    have hh := hphase.scomp_of_eq 0 harg (show 0=(-H0Q p)*id (0:ℝ) by simp)
    have H := (H0_actual_mark_derivative p h).fun_add hh
    change HasDerivAt (E3markFirst p) _ 0 at H
    simpa only [id_eq,mul_one,smul_eq_mul,add_neg_cancel] using H

end Control

section SourceMarkGeometry

private theorem t3_phase_diagonal (y : ℝ) : E t3 y=diagonal ![phase y,phase (-y),1] := by
  rw [t3,E_diagonal]
  congr 1
  funext i
  fin_cases i
  · change Complex.exp ((y:ℂ)*(Complex.I/2))=phase y
    unfold phase
    push_cast
    ring
  · change Complex.exp ((y:ℂ)*(-Complex.I/2))=phase (-y)
    unfold phase
    push_cast
    ring
  · simp

theorem equal_angle_Euler_no_phase (θ α : ℝ) :
    (G α θ α 0 1).im=0 := by
  have hu : phase α*phase (-α)=1 := by
    unfold phase
    rw [← Complex.exp_add]
    have h₀ : ((α/2:ℝ):ℂ)*Complex.I+((-α/2:ℝ):ℂ)*Complex.I=0 := by
      push_cast
      ring
    rw [h₀,Complex.exp_zero]
  have hg : G α θ α 0 1=(Real.sin (θ/2):ℂ) := by
    rw [G,t3_phase_diagonal,t2_rotation]
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change phase α*(Real.sin (θ/2):ℂ)*phase (-α)=_
    rw [mul_comm (phase α),mul_assoc,hu,mul_one]
  rw [hg,Complex.ofReal_im]

def h0LabHeight (p : Reference) (ε : ℝ) : ℝ := ε*compensatingf p
def h0Central (p : Reference) (ε : ℝ) : ℝ := (0-h0LabHeight p ε)/Real.sqrt 2
def h0EulerZ (p : Reference) (ε : ℝ) : ℝ :=
  0+p.b*((h0LabHeight p ε+0)/Real.sqrt 2)/p.a
def h0Long (p : Reference) (ε : ℝ) : ℝ :=
  p.b*0-p.a*((h0LabHeight p ε+0)/Real.sqrt 2)

def exactH0Height (p : Reference) (ε : ℝ) : ℝ :=
  (-p.a*h0Long p ε+p.a*p.b*h0EulerZ p ε-h0Central p ε)/Real.sqrt 2+
    Real.sqrt (2*p.κ)*(G (p.k*h0EulerZ p ε) p.θ (p.k*h0EulerZ p ε) 0 1).im

theorem exact_H0_registered_f (p : Reference) (h : SourceRange p) (ε : ℝ) :
    exactH0Height p ε=ε*compensatingf p := by
  rw [exactH0Height,equal_angle_Euler_no_phase,mul_zero,add_zero]
  exact quiet_fAct p.a p.b 0 (h0LabHeight p ε) 0 h.apos.ne' h.mix

private theorem leftCurrent_exact (R : M3) (ε y : ℝ) :
    leftPerturbedInv R ε y * opVelocity (leftPerturbed R ε) y = angular R ε y := by
  have he : (fun t => E t3 (-t)) = E (-t3) := by
    funext t
    simp [E,neg_smul,smul_neg]
  have hR : HasDerivAt (fun t => E t3 (-t)) (-(E t3 (-y)*t3)) y := by
    rw [he,congrFun he y,← Matrix.mul_neg]
    exact E_derivative (-t3) y
  have h := (((E_derivative Q y).mul_const (E R ε)).fun_mul hR).deriv
  change opVelocity (leftPerturbed R ε) y = _ at h
  rw [h]
  simp only [leftPerturbedInv,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E Q (-y)) (E Q y),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E Q (-y)) (E Q y),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E R (-ε)) (E R ε),E_cancel',Matrix.one_mul,
    ← Matrix.mul_assoc (E t3 y) (E t3 (-y)),E_cancel,Matrix.one_mul,angular,sub_eq_add_neg,Ad,Ad]
  simp only [Matrix.mul_assoc,neg_neg]

def h0Block (p : Reference) (ε : ℝ) : M3 :=
  blockPart p.κ p.k p.θ (h0Central p ε) (h0EulerZ p ε)
def h0BlockInv (p : Reference) (ε : ℝ) : M3 :=
  GInv (p.k*h0EulerZ p ε) p.θ (p.k*h0EulerZ p ε) * E (T0 p.κ) (-h0Central p ε)
def actualH0Field (p : Reference) (ε y : ℝ) : M3 :=
  leftPerturbed (baseR0 p) ε y*h0Block p ε

theorem actual_H0_logarithmic_norm (p : Reference) (ε y : ℝ) :
    normSq p.κ ((h0BlockInv p ε*leftPerturbedInv (baseR0 p) ε y)*
      opVelocity (actualH0Field p ε) y) =
      normSq p.κ (angular (baseR0 p) ε y) := by
  have hc : h0Block p ε*h0BlockInv p ε=1 := by
    simp only [h0Block,h0BlockInv,blockPart,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (G (p.k*h0EulerZ p ε) p.θ (p.k*h0EulerZ p ε)),
      G_inverse,Matrix.one_mul,E_cancel]
  have hleft : DifferentiableAt ℝ (leftPerturbed (baseR0 p) ε) y := by
    have he : leftPerturbed (baseR0 p) ε =
        fun t => E Q t*E (baseR0 p) ε*E (-t3) t := by
      funext t
      simp [leftPerturbed,E,neg_smul,smul_neg]
    rw [he]
    exact (((E_derivative Q y).differentiableAt.mul_const _).mul
      (E_derivative (-t3) y).differentiableAt)
  have h := (hleft.hasDerivAt.mul_const (h0Block p ε)).deriv
  change opVelocity (actualH0Field p ε) y =
    opVelocity (leftPerturbed (baseR0 p) ε) y*h0Block p ε at h
  rw [h]
  have he : (h0BlockInv p ε*leftPerturbedInv (baseR0 p) ε y)*
      (opVelocity (leftPerturbed (baseR0 p) ε) y*h0Block p ε)=
       h0BlockInv p ε*angular (baseR0 p) ε y*h0Block p ε := by
    rw [← leftCurrent_exact]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact pair_conjugation p.κ _ _ _ _ hc

def literalH0Mark (p : Reference) (ε : ℝ) : ℝ :=
  let r := B0 p+ε*compensatingB p
  (X₁ r p.y*deriv (X₂ r) p.y-X₂ r p.y*deriv (X₁ r) p.y)/2-(B0 p)^2/2-
    exactH0Height p ε*Real.sqrt (normSq p.κ
      ((h0BlockInv p ε*leftPerturbedInv (baseR0 p) ε p.y)*opVelocity (actualH0Field p ε) p.y))

theorem literal_H0_mark_agrees (p : Reference) (h : SourceRange p) :
    literalH0Mark p=H0actualMark p := by
  funext ε
  rw [literalH0Mark,actual_H0_logarithmic_norm,exact_H0_registered_f p h]
  dsimp only
  rw [circle_signed_area,H0actualMark]

theorem literal_H0_mark_derivative (p : Reference) (h : SourceRange p) :
    HasDerivAt (literalH0Mark p) (H0Q p) 0 := by
  rw [literal_H0_mark_agrees p h]
  exact H0_actual_mark_derivative p h

end SourceMarkGeometry

section Positive

private theorem Kz_unit_norm (p : Reference) (h : SourceRange p) :
    pair p.κ (Kz p.k p.θ) (Kz p.k p.θ)=p.a^2 := by
  rw [h.compact_axial]
  simpa [Kz,normSq] using Euler_line_element p.κ p.k 0 p.θ 0 1 0 0

private theorem T0_Kz (p : Reference) : pair p.κ (T0 p.κ) (Kz p.k p.θ)=0 :=
  T0_Euler_orthogonal p.κ 0 p.θ p.k 0 p.k

private theorem R0_Kz (p : Reference) : pair p.κ (R0 p) (Kz p.k p.θ)=0 :=
  offPairBlock _ _ _ (actual_R0_off p) (EulerRight_block _ _ _ _ _)

private theorem R0_T0 (p : Reference) : pair p.κ (R0 p) (T0 p.κ)=0 :=
  offPairBlock _ _ _ (actual_R0_off p) (T0_block _)

private theorem H0_metric_norm_first (p : Reference) (h : SourceRange p) :
    targetPair p.κ (H0 p) (H0 p)=1+(compensatingB p)^2+(compensatingf p)^2 := by
  obtain ⟨hU,_,_,_⟩ := explicit_R0_geometry p h
  have hR : pair p.κ (R0 p) (R0 p)=1 := hU
  have hTK := T0_Kz p
  have hKT : pair p.κ (Kz p.k p.θ) (T0 p.κ)=0 := (pair_symm _ _ _).trans hTK
  have hKR : pair p.κ (Kz p.k p.θ) (R0 p)=0 := (pair_symm _ _ _).trans (R0_Kz p)
  have hTR : pair p.κ (T0 p.κ) (R0 p)=0 := (pair_symm _ _ _).trans (R0_T0 p)
  have hm : meridianFsRate^2=1/2 := by
    rw [meridianFsRate,div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have hL : shearRate p.a p.b*p.a=p.b*meridianFsRate := by
    unfold shearRate
    field_simp [h.apos.ne']
  have hL2 : shearRate p.a p.b^2*p.a^2=p.b^2*meridianFsRate^2 := by
    linear_combination congrArg (fun t : ℝ => t^2) hL
  simp only [H0,meridianVector,addV,targetPair,add_zero,neg_zero,mul_zero,zero_mul,zero_add,
    pair_add_right,pair_add_left,pair_smul_right,pair_smul_left,hTK,hKT,hR,hKR,hTR,
    R0_Kz,R0_T0,pair_T0_self p.κ h.κpos,Kz_unit_norm p h,add_zero,zero_add,mul_one,
    mul_zero,neg_zero]
  nlinarith only [congrArg (fun z : ℝ => z*(compensatingf p)^2) hL2,
    congrArg (fun z : ℝ => z*meridianFsRate^2*(compensatingf p)^2) h.mix,
    congrArg (fun z : ℝ => z*(compensatingf p)^2) hm]

theorem H0_metric_norm_actual (p : Reference) (h : SourceRange p) :
    targetPair p.κ (H0 p) (H0 p)=1+p.S0^2*(originA p)^2/(B0 p)^4 := by
  rw [H0_metric_norm_first p h,compensatingB,compensatingf]
  have hb : B0 p≠0 := (equator_positive_radius p.S0 p.d h.radius).ne'
  field_simp [hb]
  nlinarith only [congrArg (fun z : ℝ => z*(originA p)^2) (B0_sq p h)]

private theorem Kz_phase_zero (p : Reference) (h : SourceRange p) :
    pair p.κ (Kz p.k p.θ) (normalizedPhaseCurrent p.d p.κ p.θ)=0 := by
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 2) ℝ => M 1 1)
    (actual_mark_normal_tangent_rows p h)
  simpa [markBasis,tangentReads,phaseVector] using hh

private theorem T0_phase_zero (p : Reference) (h : SourceRange p) :
    pair p.κ (T0 p.κ) (normalizedPhaseCurrent p.d p.κ p.θ)=0 := by
  have hh := congrArg (fun M : Matrix (Fin 4) (Fin 2) ℝ => M 2 1)
    (actual_mark_normal_tangent_rows p h)
  have he : meridianFsRate*pair p.κ (T0 p.κ) (normalizedPhaseCurrent p.d p.κ p.θ)=0 := by
    simpa [markBasis,tangentReads,phaseVector,Kz_phase_zero p h] using hh
  exact (mul_eq_zero.mp he).resolve_left (by unfold meridianFsRate; positivity)

private theorem H0_phase_orthogonal (p : Reference) (h : SourceRange p) :
    targetPair p.κ (H0 p) (phaseVector p)=0 := by
  have hR : pair p.κ (R0 p) (normalizedPhaseCurrent p.d p.κ p.θ)=0 := by
    rw [normalizedPhaseCurrent,pair_smul_right,phaseCurrent,
      offPairBlock _ _ _ (actual_R0_off p) (EulerRight_block _ _ _ _ _),mul_zero]
  simp only [H0,addV,phaseVector,meridianVector,targetPair,mul_zero,add_zero,zero_add,
    pair_add_left,pair_smul_left,Kz_phase_zero p h,T0_phase_zero p h,hR]

theorem phase_norm_nonnegative (p : Reference) (h : SourceRange p) :
    0≤targetPair p.κ (phaseVector p) (phaseVector p) := by
  have hN : normSq p.κ (phaseCurrent p.θ)=p.κ*(1-Real.cos p.θ) := by
    simpa [phaseCurrent,normSq] using Euler_line_element p.κ 0 0 p.θ 0 0 0 1
  simp only [targetPair,phaseVector,neg_zero,zero_mul,zero_add]
  change 0≤normSq p.κ (normalizedPhaseCurrent p.d p.κ p.θ)
  rw [normalizedPhaseCurrent,normSq_smul,hN]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg h.κpos.le (sub_nonneg.mpr (Real.cos_le_one _)))


attribute [local irreducible] H0 E3 phaseVector targetPair H0Q

theorem E3_metric_norm_exact (p : Reference) (h : SourceRange p) :
    targetPair p.κ (E3 p) (E3 p)=
      (1+(compensatingB p)^2+(compensatingf p)^2)+
        (H0Q p)^2*targetPair p.κ (phaseVector p) (phaseVector p) := by
  have h1 := H0_phase_orthogonal p h
  have h2 : targetPair p.κ (phaseVector p) (H0 p)=0 :=
    (target_symm p.κ (phaseVector p) (H0 p)).trans h1
  simp only [E3,target_add_left,target_add_right,target_smul_left,target_smul_right,
    h1,h2,mul_zero,zero_add,add_zero]
  rw [H0_metric_norm_first p h]
  ring

end Positive

section CauchyMatrix

abbrev Twelve := (Fin 4 ⊕ Fin 6) ⊕ Fin 2

def E3VerifiedColumn (p : Reference) : Twelve → ℝ :=
  Sum.elim (Sum.elim (tangentReads p (E3 p)) (E3Spatial p))
    (fun i => (![polarP (B0 p) p.y (E3 p),
      deriv (E3markFirst p) 0-deriv (fun y => polarP (B0 p) y (E3 p)) p.y] : Fin 2→ℝ) i)

theorem E3_verified_column_zero (p : Reference) (h : SourceRange p) : E3VerifiedColumn p=0 := by
  obtain ⟨ht,hs⟩ := E3_actual_tangent_spatial_null p h
  obtain ⟨hp,hq⟩ := E3_actual_registered_null p h
  funext i
  rcases i with (i|i)|i
  · simp [E3VerifiedColumn,ht]
  · simp [E3VerifiedColumn,hs]
  · fin_cases i <;> simp [E3VerifiedColumn,hp,hq.deriv,deriv_const]

def thirteenReferenceMap (p : Reference)
    (spatialOnTangents : Matrix (Fin 6) (Fin 4) ℝ)
    (markOnOther : Matrix (Fin 2) (Fin 4 ⊕ Fin 6) ℝ)
    (controlOnEarlier : Matrix (Fin 1) Twelve ℝ) : Matrix (Twelve ⊕ Fin 1) (Twelve ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (integratedReferenceRows p spatialOnTangents markOnOther)
    (Matrix.of fun i _ => E3VerifiedColumn p i) controlOnEarlier !![targetPair p.κ (E3 p) (E3 p)]


theorem actual_thirteen_reference_determinant_eq (p : Reference) (h : SourceRange p)
    (spatialOnTangents : Matrix (Fin 6) (Fin 4) ℝ)
    (markOnOther : Matrix (Fin 2) (Fin 4 ⊕ Fin 6) ℝ)
    (controlOnEarlier : Matrix (Fin 1) Twelve ℝ) :
    (thirteenReferenceMap p spatialOnTangents markOnOther controlOnEarlier).det =
      (integratedReferenceRows p spatialOnTangents markOnOther).det*
        targetPair p.κ (E3 p) (E3 p) := by
  have hZ : (Matrix.of fun i _ => E3VerifiedColumn p i : Matrix Twelve (Fin 1) ℝ)=0 := by
    ext i j
    simp [E3_verified_column_zero p h]
  rw [thirteenReferenceMap,hZ,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_one_of]

def baseTime (p : Reference) : MaterialTwelveRows.Vector := tangentTriple p 1 0 0 0
def spatialLaunch (p : Reference) (b by₀ γ : ℝ) : MaterialTwelveRows.Vector :=
  addV (smulV b (slipVector p)) (addV (smulV (-by₀) (phaseVector p)) (smulV γ (E3 p)))

def repairedTemporalVelocity (p : Reference) (ε : ℝ) (Y : MaterialTwelveRows.Vector) :
    MaterialTwelveRows.Vector :=
  addV (smulV (Real.sqrt (1+ε^2*targetPair p.κ Y Y)) (baseTime p)) (smulV ε Y)

theorem native_launch_is_tangent_normal (p : Reference) (h : SourceRange p) (b by₀ γ : ℝ) :
    tangentReads p (spatialLaunch p b by₀ γ)=0 := by
  have hh := actual_mark_normal_tangent_rows p h
  have h1 : tangentReads p (slipVector p)=0 := by
    funext i
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 2) ℝ => M i 0) hh
    simpa [markBasis] using he
  have h2 : tangentReads p (phaseVector p)=0 := by
    funext i
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 2) ℝ => M i 1) hh
    simpa [markBasis] using he
  have h3 := (E3_actual_tangent_spatial_null p h).1
  funext i
  simp [spatialLaunch,tangentReads_add,tangentReads_smul,h1,h2,h3]

theorem repaired_velocity_exact_time_norm (p : Reference) (ε : ℝ)
    (Y : MaterialTwelveRows.Vector) (hY : tangentReads p Y=0)
    (hpos : 0≤1+ε^2*targetPair p.κ Y Y) :
    targetPair p.κ (repairedTemporalVelocity p ε Y) (repairedTemporalVelocity p ε Y) = -1 := by
  have htime : targetPair p.κ (baseTime p) (baseTime p)= -1 := by
    simp [baseTime,tangentTriple,targetPair,pair]
  have hY0 : targetPair p.κ (baseTime p) Y=0 := by
    rw [reads_are_pairings] at hY
    simpa [baseTime] using congrFun hY (0:Fin 4)
  have h0Y : targetPair p.κ Y (baseTime p)=0 := (target_symm _ _ _).trans hY0
  simp only [repairedTemporalVelocity,target_add_right,target_add_left,target_smul_right,target_smul_left,
    htime,hY0,h0Y,mul_zero,zero_add,add_zero]
  have he := Real.sq_sqrt hpos
  nlinarith only [he]

/-- At the true quiet time tangent the two terms of the inverse boost
cancel, so the source optical height remains zero along its t-curve. -/
theorem quiet_time_registration_height_zero (η t : ℝ) :
    -Real.sinh η*(Real.cosh η*t)+Real.cosh η*(Real.sinh η*t)=0 := by ring

/-- The two exact independent phase readings are P=b and Q=−b′; the newly
constructed E₃ has zero readings. This gives the source differential mark
compatibility at the initial slice for any differentiable launch profile. -/
theorem temporal_launch_mark_compatible {b : ℝ→ℝ} {b' y : ℝ} (ε : ℝ)
    (hb : HasDerivAt b b' y) :
    (-ε*b')+deriv (fun q => ε*b q) y=0 := by
  rw [(hb.const_mul ε).deriv]
  ring

end CauchyMatrix

#print axioms explicit_R0_geometry
#print axioms transported_base_R0
#print axioms H0_actual_spatial_null
#print axioms H0_actual_tangent_null
#print axioms H0_actual_mark_derivative
#print axioms exact_H0_registered_f
#print axioms actual_H0_logarithmic_norm
#print axioms literal_H0_mark_derivative
#print axioms H0_metric_norm_actual
#print axioms E3_actual_registered_null
#print axioms E3_metric_norm_exact
#print axioms phase_norm_nonnegative
#print axioms actual_thirteen_reference_determinant_eq
#print axioms native_launch_is_tangent_normal
#print axioms repaired_velocity_exact_time_norm
#print axioms quiet_time_registration_height_zero
#print axioms temporal_launch_mark_compatible

end
end SAQG.Quantum.MaterialCauchyControl

