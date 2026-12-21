import Gravity.Section27Ricci
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! RECOVERY DRAFT: real Einstein contractions, effective stress and
literal local equations. Definitions and missing first half are
reconstructed; the available original null/tidal proof tail is retained.
No fresh verification or original full-file SHA identity is claimed. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
namespace SAQG.Full.Gravity.ProductScreen

def quietScalar (D : Fields) (p : Point) : ℝ :=
  s2 fun i=>s2 fun j=>D.hi p.xy i j*screenRicci D p i j

def quietGaussian (D : Fields) (p : Point) : ℝ := quietScalar D p/2

def scalarCurvature (D : Fields) (p : Point) : ℝ :=
  s4 fun i=>s4 fun j=>inverse D p i j*ricci D p i j

def einstein (D : Fields) (p : Point) (i j : Indices) : ℝ :=
  ricci D p i j-(1/2:ℝ)*metric D p i j*scalarCurvature D p

theorem actual_scalar_curvature (D : Fields) (p : Point) :
    scalarCurvature D p=invSquare (D.A p.u)*quietScalar D p := by
  have h2 : liftIndex (0:SIndices)=(2:Indices) := by decide
  have h3 : liftIndex (1:SIndices)=(3:Indices) := by decide
  have hr0 := actual_ricci_screen_block D p 0 0
  have hr1 := actual_ricci_screen_block D p 0 1
  have hr2 := actual_ricci_screen_block D p 1 0
  have hr3 := actual_ricci_screen_block D p 1 1
  simp only [h2,h3] at hr0 hr1 hr2 hr3
  simp [scalarCurvature,quietScalar,s2,s4,inverse,screenIndex,Fin.ext_iff,
    actual_ricci_lower_r,actual_ricci_upper_r,hr0,hr1,hr2,hr3]
  ring

theorem actual_einstein_axial (D : Fields) (p : Point) (i j : Indices)
    (_hi : i.val<2) (_hj : j.val<2) :
    einstein D p i j=ricci D p i j-invSquare (D.A p.u)*quietGaussian D p*metric D p i j := by
  rw [einstein,actual_scalar_curvature,quietGaussian]
  ring

theorem actual_einstein_screen (D : Fields) (p : Point) (i j : SIndices)
    (hintrinsic : screenRicci D p i j=quietGaussian D p*D.h p.xy i j) :
    einstein D p (liftIndex i) (liftIndex j)=0 := by
  have hm : metric D p (liftIndex i) (liftIndex j)=(D.A p.u)^2*D.h p.xy i j := by
    fin_cases i <;> fin_cases j <;> simp [metric,liftIndex,screenIndex,Fin.ext_iff]
  rw [einstein,actual_ricci_screen_block,actual_scalar_curvature,hm,hintrinsic,quietGaussian]
  have hA : (D.A p.u)^2*invSquare (D.A p.u)=1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (D.A_pos p.u).ne')
  linear_combination -(quietScalar D p*D.h p.xy i j/2)*hA

def materialStress (D : Fields) (ρ : Point→ℝ) (p : Point) (i j : Indices) : ℝ :=
  if i.val<2 ∧ j.val<2 then -invSquare (D.A p.u)*ρ p*metric D p i j else 0

def pulseStress (D : Fields) (P : Point→ℝ) (p : Point) (i j : Indices) : ℝ :=
  if i=0 ∧ j=0 then invSquare (D.A p.u)*P p else 0

def fieldEquation (D : Fields) (F : ℝ) (ρ P : Point→ℝ) (p : Point) (i j : Indices) : Prop :=
  2*F*einstein D p i j=materialStress D ρ p i j+pulseStress D P p i j

theorem actual_axial_determinant_and_null_inverse (D : Fields) (p : Point) :
    metric D p 0 0*metric D p 1 1-metric D p 0 1*metric D p 1 0= -1 ∧
      inverse D p 0 0=0 := by
  norm_num [metric,inverse,Fin.ext_iff]

theorem actual_pulse_covariant_rank_one (D : Fields) (P : Point→ℝ) (p : Point) (i j : Indices) :
    pulseStress D P p i j=invSquare (D.A p.u)*P p*metric D p i 1*metric D p j 1 := by
  fin_cases i <;> fin_cases j <;> simp [pulseStress,metric,Fin.ext_iff] <;> ring

theorem height_terms_cancel (D : Fields) (F : ℝ) (ρ P : Point→ℝ) (p : Point)
    (quiet : ρ p=2*F*quietGaussian D p) :
    fieldEquation D F ρ P p 0 0 ↔ 2*F*ricci D p 0 0=invSquare (D.A p.u)*P p := by
  unfold fieldEquation
  rw [actual_einstein_axial D p 0 0 (by decide) (by decide)]
  simp [materialStress,pulseStress,quiet]
  constructor <;> intro h <;> linear_combination h

theorem original_actual_screened_profile (D : Fields) (F : ℝ)
    (ρ P : Point→ℝ) (p : Point)
    (quiet : ρ p=2*F*quietGaussian D p) :
    fieldEquation D F ρ P p 0 0 ↔
      -4*F*D.A p.u*accel D p-F*screenLaplacian D p=P p := by
  rw [height_terms_cancel D F ρ P p quiet,actual_ricci_uu]
  have hn : D.A p.u≠0 := (D.A_pos p.u).ne'
  unfold invSquare
  constructor <;> intro h
  · field_simp [hn] at h
    linear_combination h
  · field_simp [hn]
    linear_combination h

def nullEll (D : Fields) (p : Point) (i : Indices) : ℝ :=
  if i=0 then 1 else if i=1 then height D p/2 else 0

def contraction (B : Indices→Indices→ℝ) (v : Indices→ℝ) : ℝ :=
  s4 (fun i => s4 (fun j=>B i j*v i*v j))

theorem original_ell_is_null (D : Fields) (p : Point) :
    contraction (metric D p) (nullEll D p)=0 := by
  simp [contraction,metric,nullEll,s4,Fin.ext_iff] <;> ring

theorem actual_original_focusing (D : Fields) (F : ℝ) (ρ P : Point→ℝ) (p : Point)
    (hF : F≠0) (quiet : ρ p=2*F*quietGaussian D p)
    (law : fieldEquation D F ρ P p 0 0) :
    contraction (ricci D p) (nullEll D p)=P p/(2*F*(D.A p.u)^2) := by
  have h := (height_terms_cancel D F ρ P p quiet).mp law
  simp [contraction,nullEll,s4,Fin.ext_iff,actual_ricci_lower_r,actual_ricci_upper_r]
  have hn : D.A p.u≠0 := (D.A_pos p.u).ne'
  unfold invSquare at h
  field_simp [hn,hF] at h ⊢
  linear_combination h

def curvatureR (D : Fields) (p : Point) (a b c d : Indices) : ℝ :=
  coordDeriv (fun q=>christoffel D q a d b) p c-
    coordDeriv (fun q=>christoffel D q a c b) p d +
  s4 (fun m=>christoffel D p a c m*christoffel D p m d b-
    christoffel D p a d m*christoffel D p m c b)

def screenTidalTrace (D : Fields) (p : Point) : ℝ :=
  s2 fun i => s4 fun b => s4 fun d =>
    curvatureR D p (liftIndex i) b (liftIndex i) d*nullEll D p b*nullEll D p d

theorem actual_dark_screen_tidal_trace (D : Fields) (p : Point) :
    screenTidalTrace D p=contraction (ricci D p) (nullEll D p) := by
  have hz (q : Point) (k j : Indices) : christoffel D q k 1 j=0 := by
    rw [actual_warped_connection]
    fin_cases k <;> fin_cases j <;> simp [conn,Fin.ext_iff]
  have hr (a b c : Indices) :
      coordDeriv (fun q => christoffel D q a b c) p 1=0 := by
    simp only [actual_warped_connection,conn_deriv_r]
  have hd (a b c : Indices) : curvatureR D p a b c 1=0 := by
    simp [curvatureR,hz,parallel_null_coordinate,hr,coordDeriv_const,s4]
  have hb (a c d : Indices) : curvatureR D p a 1 c d=0 := by
    simp [curvatureR,hz,parallel_null_coordinate,coordDeriv_const,s4]
  have ha (b c d : Indices) : curvatureR D p 0 b c d=0 := by
    simp [curvatureR,zero_upper_u_connection,coordDeriv_const,s4]
  have swap (k : Indices) : (fun q=>christoffel D q k k 0)=(fun q=>christoffel D q k 0 k) := by
    funext q
    simp only [actual_warped_connection]
    fin_cases k <;> simp [conn,Fin.ext_iff]
  have h₀ : ricci D p 0 0=s4 (fun k=>curvatureR D p k 0 k 0) := by
    simp [ricci,curvatureR,s4,swap] <;> ring
  have h₁ : curvatureR D p 1 0 1 0=0 := by
    simp [curvatureR,hz,parallel_null_coordinate,hr,coordDeriv_const,s4]
  simp [screenTidalTrace,nullEll,contraction,s2,s4,liftIndex,Fin.ext_iff,hd,hb,
    actual_ricci_lower_r,actual_ricci_upper_r]
  rw [h₀]
  simp [s4,ha,h₁]

theorem original_dark_patch_zero_tidal_trace (D : Fields) (F : ℝ)
    (ρ P : Point→ℝ) (p : Point) (hF : F≠0) (quiet : ρ p=2*F*quietGaussian D p)
    (law : fieldEquation D F ρ P p 0 0) (dark : P p=0) :
    screenTidalTrace D p=0 := by
  rw [actual_dark_screen_tidal_trace,actual_original_focusing D F ρ P p hF quiet law,
    dark,zero_div]

theorem original_absolute_focusing (M J F : ℝ) (hM : M≠0) (hJ : J≠0)
    (calibration : F=M*J/(4*Real.pi)) : 1/(2*F)=2*Real.pi/(M*J) := by
  rw [calibration]
  field_simp [hM,hJ,Real.pi_pos.ne'] <;> ring

#print axioms actual_scalar_curvature
#print axioms actual_einstein_axial
#print axioms actual_einstein_screen
#print axioms actual_axial_determinant_and_null_inverse
#print axioms actual_pulse_covariant_rank_one
#print axioms height_terms_cancel
#print axioms original_actual_screened_profile
#print axioms original_ell_is_null
#print axioms actual_original_focusing
#print axioms actual_dark_screen_tidal_trace
#print axioms original_dark_patch_zero_tidal_trace
#print axioms original_absolute_focusing
end SAQG.Full.Gravity.ProductScreen
