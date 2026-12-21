import Quantum.MaterialCauchyPivot
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite analytic Cauchy-velocity chart on the fixed exact quiet source
reference. This does not extend the chart analytically in spacetime jets or
supply the covariant second-jet/CK theorem. -/
open Matrix Set Filter
open scoped Matrix BigOperators Topology Matrix.Norms.Operator
namespace SAQG.Quantum.QuietCauchyInverse
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialTwelveRows
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

section FiniteBranch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Coefficients (ι : Type*) := ℝ × (ι→ℝ)

def quadratic (G : Matrix ι ι ℝ) (v : ι→ℝ) : ℝ := v ⬝ᵥ (G *ᵥ v)

def cauchyMap (A G : Matrix ι ι ℝ) (v : Coefficients ι) : Coefficients ι :=
  (-v.1^2+quadratic G v.2,A *ᵥ v.2)

def radicand (A G : Matrix ι ι ℝ) (g : Coefficients ι) : ℝ :=
  quadratic G (A⁻¹ *ᵥ g.2)-g.1

def cauchyBranch (A G : Matrix ι ι ℝ) (g : Coefficients ι) : Coefficients ι :=
  (Real.sqrt (radicand A G g),A⁻¹ *ᵥ g.2)

theorem genuine_branch_right_inverse (A G : Matrix ι ι ℝ) (hA : IsUnit A.det)
    (g : Coefficients ι) (hg : 0≤radicand A G g) :
    cauchyMap A G (cauchyBranch A G g)=g := by
  apply Prod.ext
  · change -(Real.sqrt (radicand A G g))^2+quadratic G (A⁻¹ *ᵥ g.2)=g.1
    rw [Real.sq_sqrt hg,radicand]
    ring
  · rw [cauchyMap,cauchyBranch,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hA,Matrix.one_mulVec]

private theorem mulVec_analytic (A : Matrix ι ι ℝ) (x : ι→ℝ) :
    AnalyticAt ℝ (fun v => A *ᵥ v) x := by
  exact (Matrix.mulVecLin A).toContinuousLinearMap.analyticAt x

private theorem coord_analytic (i : ι) (x : ι→ℝ) : AnalyticAt ℝ (fun v : ι→ℝ => v i) x :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι=>ℝ) i).analyticAt x

private theorem fst_analytic (v : Coefficients ι) :
    AnalyticAt ℝ (fun v : Coefficients ι => v.1) v := analyticAt_fst

private theorem snd_analytic (v : Coefficients ι) :
    AnalyticAt ℝ (fun v : Coefficients ι => v.2) v := analyticAt_snd

theorem quadratic_analytic (G : Matrix ι ι ℝ) (x : ι→ℝ) : AnalyticAt ℝ (quadratic G) x := by
  have ha := mulVec_analytic G x
  unfold quadratic dotProduct
  exact Finset.analyticAt_fun_sum _ (fun i _ =>
    (coord_analytic i x).mul ((coord_analytic i (G *ᵥ x)).comp ha))

private theorem analytic_positive_sqrt (a : ℝ) (ha : 0<a) : AnalyticAt ℝ Real.sqrt a := by
  have hl := (analyticAt_log ha).mul (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1/2:ℝ)) a)
  have h := analyticAt_rexp.comp hl
  apply h.congr
  filter_upwards [Ioi_mem_nhds ha] with y hy
  change Real.exp (Real.log y*(1/2))=Real.sqrt y
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy]

theorem finite_cauchy_analytic (A G : Matrix ι ι ℝ) (v : Coefficients ι) :
    AnalyticAt ℝ (cauchyMap A G) v := by
  have h1 : AnalyticAt ℝ (fun w : Coefficients ι => -w.1^2) v := ((fst_analytic v).pow 2).neg
  have h2 : AnalyticAt ℝ (fun w : Coefficients ι => quadratic G w.2) v :=
    (quadratic_analytic G v.2).comp (snd_analytic v)
  have h3 : AnalyticAt ℝ (fun w : Coefficients ι => A *ᵥ w.2) v :=
    (mulVec_analytic A v.2).comp (snd_analytic v)
  exact (h1.add h2).prod h3

theorem finite_cauchy_inverse_analytic (A G : Matrix ι ι ℝ) (g : Coefficients ι)
    (hg : 0<radicand A G g) : AnalyticAt ℝ (cauchyBranch A G) g := by
  have hx : AnalyticAt ℝ (fun w : Coefficients ι => A⁻¹ *ᵥ w.2) g :=
    (mulVec_analytic A⁻¹ g.2).comp (snd_analytic g)
  have hq1 : AnalyticAt ℝ (fun w : Coefficients ι => quadratic G (A⁻¹ *ᵥ w.2)) g :=
    AnalyticAt.comp (f := fun w : Coefficients ι => A⁻¹ *ᵥ w.2)
      (quadratic_analytic G (A⁻¹ *ᵥ g.2)) hx
  have hq : AnalyticAt ℝ (radicand A G) g := hq1.sub (fst_analytic g)
  exact ((analytic_positive_sqrt _ hg).comp hq).prod hx

theorem quiet_output_branch (A G : Matrix ι ι ℝ) :
    cauchyMap A G (1,0)=(-1,0) ∧
    cauchyBranch A G (-1,0)=(1,0) ∧
    AnalyticAt ℝ (cauchyBranch A G) (-1,0) := by
  have hq : quadratic G (0:ι→ℝ)=0 := by simp [quadratic,dotProduct]
  have hp : radicand A G (-1,0)=1 := by simp [radicand,hq]
  constructor
  · simp [cauchyMap,hq]
  constructor
  · simp [cauchyBranch,hp]
  · apply finite_cauchy_inverse_analytic
    rw [hp]
    norm_num

theorem finite_cauchy_right_inverse_near_quiet (A G : Matrix ι ι ℝ) (hA : IsUnit A.det) :
    ∀ᶠ g in 𝓝 ((-1,0):Coefficients ι),
      cauchyMap A G (cauchyBranch A G g)=g ∧ AnalyticAt ℝ (cauchyBranch A G) g := by
  let g0 : Coefficients ι := (-1,0)
  have hx : AnalyticAt ℝ (fun w : Coefficients ι => A⁻¹ *ᵥ w.2) g0 :=
    (mulVec_analytic A⁻¹ g0.2).comp (snd_analytic g0)
  have hq0 : AnalyticAt ℝ (fun w : Coefficients ι => quadratic G (A⁻¹ *ᵥ w.2)) g0 :=
    AnalyticAt.comp (f := fun w : Coefficients ι => A⁻¹ *ᵥ w.2)
      (quadratic_analytic G (A⁻¹ *ᵥ g0.2)) hx
  have hAnalytic : AnalyticAt ℝ (radicand A G) g0 := hq0.sub (fst_analytic g0)
  have hcont : ContinuousAt (radicand A G) (-1,0) := hAnalytic.continuousAt
  have hq : quadratic G (0:ι→ℝ)=0 := by simp [quadratic,dotProduct]
  have hp : radicand A G (-1,0)=1 := by simp [radicand,hq]
  have he : ∀ᶠ g in 𝓝 ((-1,0):Coefficients ι), 0<radicand A G g :=
    hcont.eventually (Ioi_mem_nhds (by rw [hp]; norm_num))
  filter_upwards [he] with g hg
  exact ⟨genuine_branch_right_inverse A G hA g hg.le,finite_cauchy_inverse_analytic A G g hg⟩


theorem quadratic_homogeneous (G : Matrix ι ι ℝ) (r : ℝ) (v : ι→ℝ) :
    quadratic G (r • v)=r^2*quadratic G v := by
  unfold quadratic
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- The actual finite directional derivative at the quiet constrained point:
the norm row has coefficient −2, and the remaining block is the source
linear matrix A, not a postulated Jacobian. -/
theorem finite_quiet_directional_derivative (A G : Matrix ι ι ℝ) (t : ℝ) (v : ι→ℝ) :
    HasDerivAt (fun ε : ℝ => cauchyMap A G (1+ε*t,ε • v)) (-2*t,A *ᵥ v) 0 := by
  have he : (fun ε : ℝ => cauchyMap A G (1+ε*t,ε • v)) =
      fun ε : ℝ => (-(1+ε*t)^2+ε^2*quadratic G v, ε • (A *ᵥ v)) := by
    funext ε
    simp [cauchyMap,quadratic_homogeneous,mulVec_smul]
  rw [he]
  have h1 := (((hasDerivAt_id (0:ℝ)).mul_const t).const_add 1).fun_pow 2
  have h2 := ((hasDerivAt_id (0:ℝ)).fun_pow 2).mul_const (quadratic G v)
  have h3 := (hasDerivAt_id (0:ℝ)).smul_const (A *ᵥ v)
  simpa using (h1.fun_neg.fun_add h2).prodMk h3


end FiniteBranch

section SourceReadings

structure RegisterJet where
  comparatorZ : ℝ
  central : ℝ
  phaseRate : ℝ

def zeroRegister : RegisterJet := ⟨0,0,0⟩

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

theorem actual_full_Euler_readout (α θ χ : ℝ) :
    G (α+χ) θ (α-χ) 0 1=(Real.sin (θ/2):ℂ)*Complex.exp ((χ:ℂ)*Complex.I) := by
  have hphase : phase (α+χ)*phase (-(α-χ))=Complex.exp ((χ:ℂ)*Complex.I) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [G,t3_phase_diagonal,t3_phase_diagonal,t2_rotation]
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  change phase (α+χ)*(Real.sin (θ/2):ℂ)*phase (-(α-χ))=_
  rw [mul_comm (phase (α+χ)),mul_assoc,hphase]

def heightRead (p : Reference) (L Zc zbar χ : ℝ) : ℝ :=
  (-p.a*L+p.a*p.b*zbar-Zc)/Real.sqrt 2+
    Real.sqrt (2*p.κ)*(G (p.k*zbar+χ) p.θ (p.k*zbar-χ) 0 1).im

theorem height_readout_actual (p : Reference) (L Zc zbar χ : ℝ) :
    heightRead p L Zc zbar χ=
      (-p.a*L+p.a*p.b*zbar-Zc)/Real.sqrt 2+phaseHeight p.κ p.θ*Real.sin χ := by
  unfold heightRead
  rw [actual_full_Euler_readout]
  have hc : G χ p.θ (-χ) 0 1=(Real.sin (p.θ/2):ℂ)*Complex.exp ((χ:ℂ)*Complex.I) :=
    literal_phase_entry _ _
  rw [← hc,marked_phase_reading]

def heightLinear (p : Reference) (V : MaterialTwelveRows.Vector) (j : RegisterJet) : ℝ :=
  (-p.a*V.longitudinal+p.a*p.b*j.comparatorZ-j.central)/Real.sqrt 2+
    phaseHeight p.κ p.θ*j.phaseRate

theorem actual_height_jet (p : Reference) (V : MaterialTwelveRows.Vector) (j : RegisterJet) :
    HasDerivAt (fun ε : ℝ => heightRead p (ε*V.longitudinal) (ε*j.central)
      (ε*j.comparatorZ) (ε*j.phaseRate)) (heightLinear p V j) 0 := by
  simp_rw [height_readout_actual]
  let c := (-p.a*V.longitudinal+p.a*p.b*j.comparatorZ-j.central)/Real.sqrt 2
  have he : (fun ε : ℝ =>
      (-p.a*(ε*V.longitudinal)+p.a*p.b*(ε*j.comparatorZ)-ε*j.central)/Real.sqrt 2+
        phaseHeight p.κ p.θ*Real.sin (ε*j.phaseRate)) =
      fun ε : ℝ => ε*c+phaseHeight p.κ p.θ*Real.sin (ε*j.phaseRate) := by
    funext ε
    unfold c
    ring
  rw [he]
  have h1 := (hasDerivAt_id (0:ℝ)).mul_const c
  have h2 := (((hasDerivAt_id (0:ℝ)).mul_const j.phaseRate).sin).const_mul (phaseHeight p.κ p.θ)
  simpa only [heightLinear,c,id_eq,zero_mul,Real.cos_zero,mul_one,one_mul] using h1.fun_add h2

def registerRows (p : Reference) (V : MaterialTwelveRows.Vector) (j : RegisterJet) : Fin 2 → ℝ :=
  ![B0 p*V.azimuthal/2,B0 p*V.radial-p.d*heightLinear p V j]

/-- Actual zero-mark reference area linearization at a registered angular
jet. The slope parameter is the angular derivative of the phase displacement. -/
theorem actual_signed_area_jet (p : Reference) (V : MaterialTwelveRows.Vector)
    (j : RegisterJet) (slope derivative : ℝ) {ell : ℝ→ℝ}
    (hEll : HasDerivAt ell derivative 0) (hEll0 : ell 0=p.d) :
    HasDerivAt
      (fun ε : ℝ => (B0 p+ε*V.radial)^2*(1+ε*slope)/2-(B0 p)^2/2-
        heightRead p (ε*V.longitudinal) (ε*j.central) (ε*j.comparatorZ) (ε*j.phaseRate)*ell ε)
      (registerRows p V j 1+(B0 p)^2*slope/2) 0 := by
  have hr := (((hasDerivAt_id (0:ℝ)).mul_const V.radial).const_add (B0 p)).fun_pow 2
  have hs := ((hasDerivAt_id (0:ℝ)).mul_const slope).const_add 1
  have hh := (actual_height_jet p V j).fun_mul hEll
  have h0 : heightRead p 0 0 0 0=0 := by rw [height_readout_actual]; simp
  have hm := (((hr.fun_mul hs).div_const 2).sub_const ((B0 p)^2/2)).fun_sub hh
  convert hm using 1 <;> simp only [id_eq,Pi.pow_apply,zero_mul,mul_zero,add_zero,pow_one,
    show (2:ℕ)-1=1 by decide,Nat.cast_ofNat,mul_one,one_mul,h0,hEll0,registerRows,
    Matrix.cons_val_one,Matrix.cons_val_zero] <;> ring

def sourceSpatialTangents (p : Reference) : Fin 3 → MaterialTwelveRows.Vector :=
  ![tangentTriple p 0 1 0 0,tangentTriple p 0 0 1 0,tangentTriple p 0 0 0 1]
def spatialTangentRegisters (p : Reference) : Fin 3 → RegisterJet :=
  ![⟨1,0,0⟩,⟨shearRate p.a p.b,meridianFsRate,0⟩,zeroRegister]
def normalRegisters (p : Reference) : Fin 6 → RegisterJet :=
  ![zeroRegister,⟨shearRate p.a p.b,-meridianFsRate,0⟩,zeroRegister,zeroRegister,zeroRegister,zeroRegister]

def actualMarkOthers (p : Reference) : Matrix (Fin 2) (Fin 3 ⊕ Fin 6) ℝ :=
  Matrix.of fun i j => Sum.elim (fun j => registerRows p (sourceSpatialTangents p j)
    (spatialTangentRegisters p j) i)
    (fun j => registerRows p (nativeNormalBasis p j) (normalRegisters p j) i) j

theorem native_quiet_spatial_metric_x_derivative (S0 x0 z x y : ℝ) (h : x0=0) :
    HasDerivAt (fun r : ℝ => z^2+x^2+(S S0 r)^2*y^2) 0 x0 := by
  subst x0
  have h := (((S_hasDeriv S0 0).fun_pow 2).mul_const (y^2)).const_add (z^2+x^2)
  simpa [S₁] using h

end SourceReadings

section PhysicalFrozenChart

abbrev EarlierDirections := (Fin 3 ⊕ Fin 6) ⊕ Fin 2
abbrev ConstraintDirections := EarlierDirections ⊕ Fin 1

def earlierSourceColumn (p : Reference) (i : EarlierDirections) : MaterialTwelveRows.Vector :=
  Sum.elim (Sum.elim (sourceSpatialTangents p) (nativeNormalBasis p)) (markBasis p) i

def sourceColumn (p : Reference) (i : ConstraintDirections) : MaterialTwelveRows.Vector :=
  Sum.elim (earlierSourceColumn p) (fun _ => E3 p) i

/-- Actual target pairing on the spatial/registered/compensated directions.
The removed basis column X_t^0 has norm -1 and is orthogonal to these. -/
def sourceQuadraticMatrix (p : Reference) : Matrix ConstraintDirections ConstraintDirections ℝ :=
  Matrix.of fun i j => targetPair p.κ (sourceColumn p i) (sourceColumn p j)

theorem sourceColumn_time_zero (p : Reference) (i : ConstraintDirections) :
    (sourceColumn p i).time=0 := by
  rcases i with (((i|i)|i)|i)
  · fin_cases i <;> simp [sourceColumn,earlierSourceColumn,sourceSpatialTangents,tangentTriple]
  · fin_cases i <;> simp [sourceColumn,earlierSourceColumn,nativeNormalBasis,meridianVector]
  · fin_cases i <;> simp [sourceColumn,earlierSourceColumn,markBasis,slipVector,phaseVector]
  · simp [sourceColumn,E3,H0,addV,smulV,meridianVector,phaseVector]

theorem actual_time_orthogonal_to_source_columns (p : Reference) (i : ConstraintDirections) :
    targetPair p.κ (baseTime p) (sourceColumn p i)=0 := by
  simp [targetPair,baseTime,tangentTriple,sourceColumn_time_zero,pair]

def sourceEarlierLinear (p : Reference) : Matrix EarlierDirections EarlierDirections ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (diagonal ![1,1,p.S0^2]) 0 0 (actualResponse p))
    0 (actualMarkOthers p) 1

def sourcePivot (p : Reference) : ℝ :=
  (1+(compensatingB p)^2+(compensatingf p)^2)+
    (H0Q p)^2*targetPair p.κ (phaseVector p) (phaseVector p)

def sourceLinearMatrix (p : Reference) : Matrix ConstraintDirections ConstraintDirections ℝ :=
  Matrix.fromBlocks (sourceEarlierLinear p) 0
    (Matrix.of fun _ j => targetPair p.κ (E3 p) (earlierSourceColumn p j))
    !![sourcePivot p]

theorem source_w1_readout (p : Reference) (h : SourceRange p) :
    sourcePivot p=targetPair p.κ (E3 p) (E3 p) := (E3_metric_norm_exact p h).symm

theorem source_linear_det_formula (p : Reference) :
    (sourceLinearMatrix p).det=p.S0^2*(actualResponse p).det*sourcePivot p := by
  rw [sourceLinearMatrix,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_one_of,sourceEarlierLinear,
    Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₁₂,Matrix.det_diagonal,Matrix.det_one]
  simp [Fin.prod_univ_succ]

attribute [local irreducible] sourcePivot sourceLinearMatrix sourceQuadraticMatrix actualResponse
  E3 targetPair phaseVector compensatingB compensatingf H0Q

theorem source_pivot_positive (p : Reference) (h : SourceRange p) : (0:ℝ)<sourcePivot p := by
  have hp := sealed_actual_thirteenth_pivot_positive p h
  rw [← source_w1_readout p h] at hp
  exact hp

theorem frozen_source_linear_invertible (p : Reference) (h : SourceRange p) :
    IsUnit (sourceLinearMatrix p).det := by
  rw [isUnit_iff_ne_zero,source_linear_det_formula]
  have hS : p.S0 ≠ 0 := by
    intro h0
    have hh := h.radius
    rw [h0,zero_pow (by decide : (2:ℕ)≠0),zero_sub] at hh
    nlinarith
  have hX := actual_six_spatial_determinant p h.dpos h.radius h.κpos h.k_ne h.θpos h.θπ h.apos h.bpos h.mix
  have hn : sourcePivot p≠0 := (source_pivot_positive p h).ne'
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hS) hX) hn

def actualFrozenSourceCauchy (p : Reference) : Coefficients ConstraintDirections →
    Coefficients ConstraintDirections := cauchyMap (sourceLinearMatrix p) (sourceQuadraticMatrix p)

def actualFrozenSourceBranch (p : Reference) : Coefficients ConstraintDirections →
    Coefficients ConstraintDirections := cauchyBranch (sourceLinearMatrix p) (sourceQuadraticMatrix p)

theorem frozen_source_cauchy_analytic (p : Reference) (v : Coefficients ConstraintDirections) :
    AnalyticAt ℝ (actualFrozenSourceCauchy p) v := finite_cauchy_analytic _ _ _

theorem frozen_source_directional_derivative (p : Reference) (v : ℝ) (c : ConstraintDirections→ℝ) :
    HasDerivAt (fun ε : ℝ => actualFrozenSourceCauchy p (1+ε*v,ε • c))
      (-2*v,sourceLinearMatrix p *ᵥ c) 0 :=
  finite_quiet_directional_derivative (sourceLinearMatrix p) (sourceQuadraticMatrix p) v c

theorem frozen_source_analytic_right_inverse (p : Reference) (h : SourceRange p) :
    ∀ᶠ g in 𝓝 ((-1,0):Coefficients ConstraintDirections),
      actualFrozenSourceCauchy p (actualFrozenSourceBranch p g)=g ∧
        AnalyticAt ℝ (actualFrozenSourceBranch p) g := by
  unfold actualFrozenSourceCauchy actualFrozenSourceBranch
  exact finite_cauchy_right_inverse_near_quiet (sourceLinearMatrix p) (sourceQuadraticMatrix p)
    (frozen_source_linear_invertible p h)

end PhysicalFrozenChart

#print axioms genuine_branch_right_inverse
#print axioms finite_cauchy_analytic
#print axioms finite_cauchy_inverse_analytic
#print axioms finite_cauchy_right_inverse_near_quiet
#print axioms finite_quiet_directional_derivative
#print axioms actual_full_Euler_readout
#print axioms actual_height_jet
#print axioms actual_signed_area_jet
#print axioms native_quiet_spatial_metric_x_derivative
#print axioms actual_time_orthogonal_to_source_columns
#print axioms source_w1_readout
#print axioms source_linear_det_formula
#print axioms frozen_source_cauchy_analytic
#print axioms frozen_source_directional_derivative
#print axioms frozen_source_analytic_right_inverse

end
end SAQG.Quantum.QuietCauchyInverse

