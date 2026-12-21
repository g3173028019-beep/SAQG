import Quantum.MaterialPhaseBounds
import Quantum.CompactBody

/-! §9 pointwise reference rank. Lorentz-isometric equatorial frame, actual
six metric directions, and two independently measured registration directions. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators
namespace SAQG.Quantum.MaterialTwelveRows
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 500000

def B0 (p : Reference) : ℝ := B p.S0 p.d 0

structure SourceRange (p : Reference) : Prop where
  dpos : 0<p.d
  radius : 0<p.S0^2-p.d^2
  κpos : 0<p.κ
  k_ne : p.k≠0
  θpos : 0<p.θ
  θπ : p.θ<Real.pi
  apos : 0<p.a
  bpos : 0<p.b
  mix : p.a^2+p.b^2=1
  compact_axial : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ)
  compact_radius : p.d^2=3*p.κ/2

structure Vector where
  time : ℝ
  longitudinal : ℝ
  radial : ℝ
  azimuthal : ℝ
  arcNormal : ℝ
  compact : M3

def tangentTriple (p : Reference) (t z x y : ℝ) : Vector :=
  ⟨t,p.b*z-p.a*meridianFsRate*x,0,B0 p*y,0,
    x • Kx p.κ p.k p.θ (shearRate p.a p.b)+z • Kz p.k p.θ+y • J p.y⟩

def targetPair (κ : ℝ) (u v : Vector) : ℝ :=
  -u.time*v.time+u.longitudinal*v.longitudinal+u.radial*v.radial+
    u.azimuthal*v.azimuthal+u.arcNormal*v.arcNormal+pair κ u.compact v.compact

theorem unboosted_arc_isometry (κ η : ℝ) (u v : Vector) :
    let T (w : Vector) := Real.cosh η*w.time+Real.sinh η*w.longitudinal;
    let L (w : Vector) := Real.sinh η*w.time+Real.cosh η*w.longitudinal;
    -(T u)*(T v)+(L u)*(L v)+u.radial*v.radial+u.azimuthal*v.azimuthal+
      u.arcNormal*v.arcNormal+pair κ u.compact v.compact=targetPair κ u v := by
  dsimp [targetPair]
  linear_combination (u.longitudinal*v.longitudinal-u.time*v.time)*
    Real.cosh_sq_sub_sinh_sq η

def tangentReads (p : Reference) (v : Vector) : Fin 4 → ℝ :=
  ![-v.time,
    p.b*v.longitudinal+pair p.κ (Kz p.k p.θ) v.compact,
    -(p.a*meridianFsRate)*v.longitudinal+
      meridianFsRate*pair p.κ (T0 p.κ) v.compact+
      shearRate p.a p.b*pair p.κ (Kz p.k p.θ) v.compact,
    B0 p*v.azimuthal+pair p.κ (J p.y) v.compact]

theorem reads_are_pairings (p : Reference) (v : Vector) :
    tangentReads p v =
      ![targetPair p.κ (tangentTriple p 1 0 0 0) v,
        targetPair p.κ (tangentTriple p 0 1 0 0) v,
        targetPair p.κ (tangentTriple p 0 0 1 0) v,
        targetPair p.κ (tangentTriple p 0 0 0 1) v] := by
  funext i
  fin_cases i <;>
    simp [tangentReads,targetPair,tangentTriple,Kx,meridianFsRate,pair_add_left,
      pair_smul_left,show pair p.κ (0:M3) v.compact=0 by simp [pair]]
  ring

def tangentBasis (p : Reference) : Fin 4 → Vector :=
  ![tangentTriple p 1 0 0 0,tangentTriple p 0 1 0 0,
    tangentTriple p 0 0 1 0,tangentTriple p 0 0 0 1]

def tangentGram (p : Reference) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => tangentReads p (tangentBasis p j) i

private theorem Kz_Kz (p : Reference) (h : SourceRange p) :
    pair p.κ (Kz p.k p.θ) (Kz p.k p.θ)=p.a^2 := by
  rw [h.compact_axial]
  simpa only [Kz,normSq,add_zero,zero_add,mul_zero,zero_smul,mul_one,sub_zero,one_pow,zero_pow
    (by decide : (2:ℕ)≠0)] using Euler_line_element p.κ p.k 0 p.θ 0 1 0 0

private theorem T0_Kz (p : Reference) : pair p.κ (T0 p.κ) (Kz p.k p.θ)=0 :=
  T0_Euler_orthogonal p.κ 0 p.θ p.k 0 p.k

private theorem J_Kz (p : Reference) : pair p.κ (J p.y) (Kz p.k p.θ)=0 :=
  actual_J_block_orthogonal p.κ p.y _ (EulerRight_block 0 p.θ p.k 0 p.k)

private theorem J_T0 (p : Reference) : pair p.κ (J p.y) (T0 p.κ)=0 :=
  actual_J_block_orthogonal p.κ p.y _ (T0_block p.κ)

private theorem T0_J (p : Reference) : pair p.κ (T0 p.κ) (J p.y)=0 :=
  (pair_symm _ _ _).trans (J_T0 p)

private theorem Kz_J (p : Reference) : pair p.κ (Kz p.k p.θ) (J p.y)=0 :=
  (pair_symm _ _ _).trans (J_Kz p)

private theorem Kz_T0 (p : Reference) : pair p.κ (Kz p.k p.θ) (T0 p.κ)=0 :=
  (pair_symm _ _ _).trans (T0_Kz p)

private theorem J_J (p : Reference) (h : SourceRange p) :
    pair p.κ (J p.y) (J p.y)=p.d^2 := (actual_J_norm p.κ p.y).trans h.compact_radius.symm

private theorem radial_sq (p : Reference) (h : SourceRange p) : (B0 p)^2=p.S0^2-p.d^2 := by
  simpa [B0,B,S] using Real.sq_sqrt h.radius.le

theorem tangentGram_diagonal (p : Reference) (h : SourceRange p) :
    tangentGram p=diagonal ![-1,1,1,p.S0^2] := by
  have hs : meridianFsRate^2=1/2 := by
    rw [meridianFsRate,div_pow,one_pow,Real.sq_sqrt (by norm_num)]
  have hL : shearRate p.a p.b*p.a=p.b*meridianFsRate := by
    unfold shearRate
    field_simp [h.apos.ne']
  have hL2 : shearRate p.a p.b^2*p.a^2=p.b^2*meridianFsRate^2 := by
    linear_combination congrArg (fun t : ℝ => t^2) hL
  have hrad := radial_sq p h
  have hMix := h.mix
  have hX : Kx p.κ p.k p.θ (shearRate p.a p.b) =
      meridianFsRate • T0 p.κ+shearRate p.a p.b • Kz p.k p.θ := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tangentGram,tangentReads,tangentBasis,tangentTriple,hX,
      pair_add_right,pair_smul_right, Kz_Kz p h, J_J p h, T0_Kz, Kz_T0,J_T0,T0_J,
      J_Kz,Kz_J,pair_T0_self p.κ h.κpos,
      show ∀ X : M3, pair p.κ X 0=0 from fun X=>by simp [pair]]
    <;> nlinarith only [hs,hL,hL2,hrad,hMix,
      congrArg (fun t : ℝ => t*meridianFsRate^2) hMix,
      congrArg (fun t : ℝ => t*p.a) hL]

def meridianVector (p : Reference) (db df : ℝ) : Vector :=
  ⟨0,-p.a*meridianFsRate*df,db,0,0,
    (-meridianFsRate*df) • T0 p.κ+(shearRate p.a p.b*df) • Kz p.k p.θ⟩

def nativeNormalBasis (p : Reference) : Fin 6 → Vector :=
  ![meridianVector p 1 0, meridianVector p 0 1,
    ⟨0,0,0,0,0,transported testC p.y⟩,⟨0,0,0,0,0,transported testZ p.y⟩,
    ⟨0,0,0,0,1,0⟩,⟨0,0,0,0,0,t2⟩]

def slipR (p : Reference) : M3 := (-2/p.d^2:ℝ) • A
def slipVector (p : Reference) : Vector :=
  ⟨0,0,0,2/B0 p,0,transported (slipR p) p.y⟩
def phaseVector (p : Reference) : Vector :=
  ⟨0,0,0,0,0,normalizedPhaseCurrent p.d p.κ p.θ⟩

def markBasis (p : Reference) : Fin 2 → Vector := ![slipVector p,phaseVector p]

theorem slip_transport (p : Reference) :
    transported (slipR p) p.y=(-2/p.d^2:ℝ) • J p.y := by
  exact Ad_smul _ _ _ _

private theorem Kz_t2 (p : Reference) : pair p.κ (Kz p.k p.θ) t2=0 := by
  rw [actual_Kz,sub_eq_add_neg]
  simp only [pair_smul_left,pair_add_left,pair_t3_t2,← neg_smul]
  rw [pair_symm p.κ t1 t2,pair_t2_t1]
  ring

private theorem pair_neg_right (κ : ℝ) (X Y : M3) :
    pair κ X (-Y)=-pair κ X Y := by simp [pair]

private theorem T0_phase (p : Reference) :
    pair p.κ (T0 p.κ) (normalizedPhaseCurrent p.d p.κ p.θ)=0 := by
  simp only [normalizedPhaseCurrent,equator_phase_current,pair_smul_right,pair_add_right,
    pair_T0_t3,pair_T0_t1,mul_zero,add_zero]

private theorem J_phase (p : Reference) :
    pair p.κ (J p.y) (normalizedPhaseCurrent p.d p.κ p.θ)=0 := by
  rw [normalizedPhaseCurrent,pair_smul_right,phaseCurrent,
    actual_J_block_orthogonal p.κ p.y _ (EulerRight_block _ _ _ _ _),mul_zero]

private theorem t1_self (κ : ℝ) : pair κ t1 t1=κ/2 := by
  have h : (t1*t1).trace=-(1/2:ℂ) := by
    norm_num [t1,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ]
    calc
      _ = (Complex.I*Complex.I)/2 := by ring
      _ = _ := by rw [Complex.I_mul_I,neg_div]
  rw [pair,h]
  norm_num
  ring

private theorem Kz_phase (p : Reference) :
    pair p.κ (Kz p.k p.θ) (normalizedPhaseCurrent p.d p.κ p.θ)=0 := by
  rw [normalizedPhaseCurrent,pair_smul_right]
  have hK : pair p.κ (Kz p.k p.θ) (phaseCurrent p.θ)=0 := by
    rw [actual_Kz,equator_phase_current,sub_eq_add_neg]
    simp only [pair_smul_left,pair_smul_right,pair_add_left,pair_add_right,← neg_smul,
      pair_t3_self,pair_t3_t1,t1_self,show pair p.κ t1 t3=0 from
        (pair_symm _ _ _).trans (pair_t3_t1 _),mul_zero,zero_add,add_zero]
    have hh := congrArg (fun z : ℝ => z*(p.κ/2)*p.k) (Real.sin_sq_add_cos_sq p.θ)
    nlinarith only [hh]
  rw [hK,mul_zero]

private theorem reads_meridian (p : Reference) (h : SourceRange p) (db df : ℝ) :
    tangentReads p (meridianVector p db df)=0 := by
  have hL : shearRate p.a p.b*p.a=p.b*meridianFsRate := by
    unfold shearRate
    field_simp [h.apos.ne']
  have hL2 : shearRate p.a p.b^2*p.a^2=p.b^2*meridianFsRate^2 := by
    linear_combination congrArg (fun t : ℝ => t^2) hL
  funext i
  fin_cases i <;>
    simp [tangentReads,meridianVector,pair_add_right,pair_smul_right,pair_neg_right,Kz_Kz p h,
      J_Kz,J_T0,Kz_T0,T0_Kz,pair_T0_self p.κ h.κpos] <;>
    nlinarith only [
      congrArg (fun t : ℝ => t*p.a*df) hL,
      congrArg (fun t : ℝ => t*df) hL2,
      congrArg (fun t : ℝ => t*meridianFsRate^2*df) h.mix]

private theorem reads_off (p : Reference) (X : M3) (hoff : Off X) (hJ : pair p.κ (J p.y) X=0) :
    tangentReads p ⟨0,0,0,0,0,X⟩=0 := by
  have hb (Y : M3) (hY : Block Y) : pair p.κ Y X=0 := by
    rw [pair_symm,pair,trace_block_off X Y hoff hY]
    simp
  have hZ := hb (Kz p.k p.θ) (EulerRight_block 0 p.θ p.k 0 p.k)
  have h0 := hb (T0 p.κ) (T0_block _)
  funext i
  fin_cases i <;> simp [tangentReads,hJ,hZ,h0]

private theorem transported_spinor_Off (p : Reference) (X : M3) (hX : Off X) :
    Off (transported X p.y) := by
  unfold transported Ad
  rw [t3,E_diagonal,E_diagonal]
  intro i j h
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,hX i j h]

theorem actual_six_normal_tangent_rows (p : Reference) (h : SourceRange p) :
    (Matrix.of fun i j => tangentReads p (nativeNormalBasis p j) i :
      Matrix (Fin 4) (Fin 6) ℝ)=0 := by
  have hc : tangentReads p ⟨0,0,0,0,0,transported testC p.y⟩=0 := by
    apply reads_off
    · exact transported_spinor_Off _ _ (test_Rc_off _ _)
    · rw [transported_testC,actual_J_spinor]
      exact test_Rc_normal _ _ _
  have hz : tangentReads p ⟨0,0,0,0,0,transported testZ p.y⟩=0 := by
    apply reads_off
    · exact transported_spinor_Off _ _ (test_Rz_off _ _)
    · rw [transported_testZ,actual_J_spinor]
      exact test_Rz_normal _ _ _
  have hw : tangentReads p ⟨0,0,0,0,1,0⟩=0 := by
    funext i
    fin_cases i <;> simp [tangentReads,pair]
  have hl : tangentReads p ⟨0,0,0,0,0,t2⟩=0 := by
    have ht := actual_J_block_orthogonal p.κ p.y t2 t2_generator_block
    funext i
    fin_cases i <;> simp [tangentReads,pair_T0_t2,Kz_t2,ht]
  ext i j
  fin_cases j <;> simp [nativeNormalBasis,reads_meridian p h,hc,hz,hw,hl]

theorem actual_mark_normal_tangent_rows (p : Reference) (h : SourceRange p) :
    (Matrix.of fun i j => tangentReads p (markBasis p j) i :
      Matrix (Fin 4) (Fin 2) ℝ)=0 := by
  have hs : tangentReads p (slipVector p)=0 := by
    funext i
    fin_cases i <;>
      simp [tangentReads,slipVector,slip_transport,pair_smul_right,T0_J,Kz_J,J_J p h]
    have hB0 : B0 p≠0 := (equator_positive_radius p.S0 p.d h.radius).ne'
    field_simp [hB0,h.dpos.ne'] <;> ring
  have hp : tangentReads p (phaseVector p)=0 := by
    funext i
    fin_cases i <;> simp [tangentReads,phaseVector,J_phase,T0_phase,Kz_phase]
  ext i j
  fin_cases j <;> simp [markBasis,hs,hp]

/-! These two normal columns have zero spatial response for distinct
source-geometric reasons: the relative circular slip, and constant Euler phase. -/
section MetricNull

private theorem cyclic_bracket_self (κ : ℝ) (L J : M3) : pair κ (bracket L J) J=0 := by
  unfold pair bracket
  rw [Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_mul_cycle L J J,sub_self]
  simp

theorem actual_slip_compact_column_zero (p : Reference) (h : SourceRange p) :
    compactColumn p (slipR p)=0 := by
  have ho : Off (slipR p) := by
    intro i j hij
    simp [slipR,A_off i j hij]
  have hJ := (actual_J_angular_derivative p.y).deriv
  change opVelocity J p.y = _ at hJ
  rw [compactColumn_eq p (slipR p) h.dpos h.radius ho,slip_transport,hJ]
  funext i
  fin_cases i <;> simp [pair_smul_right,cyclic_bracket_self]

/-- Euclidean polar part of the spatial metric of the rigidly shifted lab
circle, with the actual quiet meridian slope. Entry order is xx,yy,xy,zy,zz,zx. -/
def slipLabPolarMetrics (p : Reference) (ε : ℝ) : Fin 6 → ℝ :=
  let α := p.y+(2/(B0 p)^2)*ε
  let r := B0 p
  let bp := B₁ p.S0 p.d 0
  ![(bp*Real.cos α)^2+(bp*Real.sin α)^2,
    (-r*Real.sin α)^2+(r*Real.cos α)^2,
    (bp*Real.cos α)*(-r*Real.sin α)+(bp*Real.sin α)*(r*Real.cos α),0,0,0]

theorem actual_slip_lab_column_zero (p : Reference) :
    (fun i => deriv (fun ε => slipLabPolarMetrics p ε i) 0 : Fin 6 → ℝ)=0 := by
  have he (ε : ℝ) : slipLabPolarMetrics p ε = ![0,(B0 p)^2,0,0,0,0] := by
    funext i
    fin_cases i <;> simp [slipLabPolarMetrics,(equator_values p.S0 p.d).2.1]
    linear_combination (B0 p)^2*Real.sin_sq_add_cos_sq (p.y+2/(B0 p)^2*ε)
  funext i
  simp only [he,deriv_const,Pi.zero_apply]

def phaseNorm (p : Reference) (χ x y z : ℝ) : ℝ :=
  let U := fun s : ℝ => referenceCompact p.κ p.k (p.y+y*s)
    (0+meridianFsRate*x*s) (0+(z+shearRate p.a p.b*x)*s) (p.θ+0*s) (χ+0*s)
  normSq p.κ (referenceRotatedLeft p.κ p.k p.y 0 0 p.θ χ (opVelocity U 0))

def phaseMetrics (p : Reference) (χ : ℝ) : Fin 6 → ℝ :=
  let xx := phaseNorm p χ 1 0 0
  let yy := phaseNorm p χ 0 1 0
  let zz := phaseNorm p χ 0 0 1
  ![xx,yy,(phaseNorm p χ 1 1 0-xx-yy)/2,
    (phaseNorm p χ 0 1 1-zz-yy)/2,zz,(phaseNorm p χ 1 0 1-zz-xx)/2]

theorem constant_phase_spatial_metric (p : Reference) (h : SourceRange p) (χ : ℝ) :
    phaseMetrics p χ=phaseMetrics p 0 := by
  have hN (u x y z : ℝ) : phaseNorm p u x y z =
      (3*p.κ/2)*y^2+(meridianFsRate*x)^2+
        p.κ*p.k^2*(1+Real.cos p.θ)*(z+shearRate p.a p.b*x)^2 := by
    simpa [phaseNorm] using actual_combined_reference_line p.κ p.k p.y 0 0 p.θ u y
      (meridianFsRate*x) (z+shearRate p.a p.b*x) 0 0 h.κpos
  have H (x y z : ℝ) : phaseNorm p χ x y z=phaseNorm p 0 x y z := by
    rw [hN,hN]
  simp only [phaseMetrics,H]

def phaseScale (p : Reference) : ℝ := -(1/(p.d*phaseHeight p.κ p.θ))

def markSpatialColumns (p : Reference) : Fin 2 → Fin 6 → ℝ :=
  ![fun i => compactColumn p (slipR p) i+deriv (fun ε => slipLabPolarMetrics p ε i) 0,
    fun i => deriv (fun ε => phaseMetrics p (phaseScale p*ε) i) 0]

theorem actual_mark_spatial_columns_zero (p : Reference) (h : SourceRange p) :
    markSpatialColumns p=0 := by
  have hL := actual_slip_lab_column_zero p
  funext i j
  fin_cases i
  · change compactColumn p (slipR p) j+deriv (fun ε => slipLabPolarMetrics p ε j) 0=0
    rw [actual_slip_compact_column_zero p h,congrFun hL j]
    simp
  · simp [markSpatialColumns,constant_phase_spatial_metric p h]

end MetricNull

section Marks

/-- Derivative in the y-certifying tangent variable. The compact tangent
derivative carries zero coefficient because f_act vanishes at the rest equator. -/
def polarP (r y : ℝ) (V : Vector) : ℝ :=
  let vx := V.radial*Real.cos y-V.azimuthal*Real.sin y
  let vy := V.radial*Real.sin y+V.azimuthal*Real.cos y
  deriv (fun ε : ℝ => (X₁ r y*(deriv (X₂ r) y+ε*vy)-
    X₂ r y*(deriv (X₁ r) y+ε*vx))/2) 0

theorem literal_P_covector (r y : ℝ) (V : Vector) : polarP r y V=r*V.azimuthal/2 := by
  let vx := V.radial*Real.cos y-V.azimuthal*Real.sin y
  let vy := V.radial*Real.sin y+V.azimuthal*Real.cos y
  have h1 := (((hasDerivAt_id (0:ℝ)).mul_const vy).const_add (deriv (X₂ r) y)).const_mul (X₁ r y)
  have h2 := (((hasDerivAt_id (0:ℝ)).mul_const vx).const_add (deriv (X₁ r) y)).const_mul (X₂ r y)
  have hr := ((h1.fun_sub h2).div_const 2).deriv
  change polarP r y V=(X₁ r y*(1*vy)-X₂ r y*(1*vx))/2 at hr
  rw [hr]
  unfold X₁ X₂ vx vy
  linear_combination (r*V.azimuthal/2)*Real.sin_sq_add_cos_sq y

def slipShift (p : Reference) : ℝ := 2/(B0 p)^2

def slipAreaMark (p : Reference) (ε y : ℝ) : ℝ :=
  let F₁ := fun q => X₁ (B0 p) (q+slipShift p*ε)
  let F₂ := fun q => X₂ (B0 p) (q+slipShift p*ε)
  (F₁ y*deriv F₂ y-F₂ y*deriv F₁ y)/2-(B0 p)^2/2

/-- Both block scalar coordinates are held fixed in the actual middle
off-block insertion; its phase height is identically zero. Thus this shifted
lab area is the entire equatorial mark for the relative-slip family. -/
theorem actual_slip_area_mark_zero (p : Reference) (ε y : ℝ) :
    slipAreaMark p ε y=0 := by
  unfold slipAreaMark
  dsimp only
  let z := y+slipShift p*ε
  have harg := (hasDerivAt_id y).add_const (slipShift p*ε)
  have H₁ : HasDerivAt (X₁ (B0 p)) (B0 p*(-Real.sin z)) z :=
    (Real.hasDerivAt_cos z).const_mul _
  have H₂ : HasDerivAt (X₂ (B0 p)) (B0 p*Real.cos z) z :=
    (Real.hasDerivAt_sin z).const_mul _
  have h1 := (H₁.scomp y harg).deriv
  have h2 := (H₂.scomp y harg).deriv
  change deriv (fun q => X₁ (B0 p) (q+slipShift p*ε)) y=1*(B0 p*(-Real.sin z)) at h1
  change deriv (fun q => X₂ (B0 p) (q+slipShift p*ε)) y=1*(B0 p*Real.cos z) at h2
  rw [h1,h2]
  change (X₁ (B0 p) z*(1*(B0 p*Real.cos z))-
    X₂ (B0 p) z*(1*(B0 p*(-Real.sin z))))/2-(B0 p)^2/2=0
  unfold X₁ X₂
  linear_combination ((B0 p)^2/2)*Real.sin_sq_add_cos_sq z

theorem actual_slip_azimuth_speed (p : Reference) (_h : SourceRange p) :
    HasDerivAt (fun ε : ℝ => (B0 p)*(slipShift p*ε)) (2/B0 p) 0 := by
  have hh := ((hasDerivAt_id (0:ℝ)).const_mul (slipShift p)).const_mul (B0 p)
  have he : B0 p*(slipShift p*1)=2/B0 p := by
    unfold slipShift
    field_simp [(equator_positive_radius p.S0 p.d _h.radius).ne']
  rw [he] at hh
  exact hh

def sourceMarkVariation (p : Reference) (i : Fin 2) : ℝ → ℝ :=
  (![fun ε => slipAreaMark p ε p.y,
    fun ε => equatorMark (B0 p) p.κ p.θ p.y (phaseScale p*ε)] : Fin 2 → ℝ → ℝ) i

def markCovectorEntries (p : Reference) (i : Fin 2) : Fin 2 → ℝ :=
  ![polarP (B0 p) p.y (markBasis p i),
    deriv (sourceMarkVariation p i) 0-
      deriv (fun y => polarP (B0 p) y (markBasis p i)) p.y]

theorem actual_independent_mark_readings (p : Reference) (h : SourceRange p) :
    (Matrix.of fun i j => markCovectorEntries p j i : Matrix (Fin 2) (Fin 2) ℝ)=1 := by
  have hP1 (y : ℝ) : polarP (B0 p) y (markBasis p 0)=1 := by
    rw [literal_P_covector]
    simp [markBasis,slipVector]
    have hB0 : B0 p≠0 := (equator_positive_radius p.S0 p.d h.radius).ne'
    calc _ = B0 p/B0 p := by ring
         _ = 1 := div_self hB0
  have hP2 (y : ℝ) : polarP (B0 p) y (markBasis p 1)=0 := by
    simp [literal_P_covector,markBasis,phaseVector]
  have hV1 : deriv (sourceMarkVariation p 0) 0=0 := by
    simp [sourceMarkVariation,actual_slip_area_mark_zero]
  have hV2 : deriv (sourceMarkVariation p 1) 0=1 := by
    simpa only [sourceMarkVariation,Fin.isValue,Matrix.cons_val_one,Matrix.cons_val_zero,phaseScale] using
      (normalized_mark_phase_derivative (B0 p) p.κ p.θ p.y p.d h.dpos h.κpos h.compact_radius
        h.θpos h.θπ).deriv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [markCovectorEntries,hP1,hP2,hV1,hV2]

end Marks

section Twelve

def tangentNormalBlock (p : Reference) : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j => tangentReads p (nativeNormalBasis p j) i
def tangentMarkBlock (p : Reference) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j => tangentReads p (markBasis p j) i
def spatialMarkBlock (p : Reference) : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j => markSpatialColumns p j i
def markBlock (p : Reference) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => markCovectorEntries p j i

/-- Irrelevant entries of the spatial and mark rows may take their exact
source values; the rank argument needs no assumption about them. -/
def integratedReferenceRows (p : Reference) (spatialOnTangents : Matrix (Fin 6) (Fin 4) ℝ)
    (markOnOther : Matrix (Fin 2) (Fin 4 ⊕ Fin 6) ℝ) :
    Matrix ((Fin 4 ⊕ Fin 6) ⊕ Fin 2) ((Fin 4 ⊕ Fin 6) ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (tangentGram p) (tangentNormalBlock p) spatialOnTangents (actualResponse p))
    (Matrix.of fun i j => Sum.elim (fun it => tangentMarkBlock p it j) (fun is =>
      spatialMarkBlock p is j) i)
    markOnOther (markBlock p)

theorem actual_twelve_reference_rows (p : Reference) (h : SourceRange p)
    (spatialOnTangents : Matrix (Fin 6) (Fin 4) ℝ)
    (markOnOther : Matrix (Fin 2) (Fin 4 ⊕ Fin 6) ℝ) :
    let A := integratedReferenceRows p spatialOnTangents markOnOther
    A.det=-(p.S0^2)*(actualResponse p).det ∧ A.det≠0 := by
  dsimp only
  have hST : tangentNormalBlock p=0 := actual_six_normal_tangent_rows p h
  have hTM : tangentMarkBlock p=0 := actual_mark_normal_tangent_rows p h
  have hSM : spatialMarkBlock p=0 := by
    ext i j
    simp [spatialMarkBlock,actual_mark_spatial_columns_zero p h]
  have hM : markBlock p=1 := actual_independent_mark_readings p h
  have hzero : (Matrix.of fun i j => Sum.elim (fun it => tangentMarkBlock p it j)
      (fun is => spatialMarkBlock p is j) i : Matrix (Fin 4 ⊕ Fin 6) (Fin 2) ℝ)=0 := by
    ext i j
    cases i <;> simp [hTM,hSM]
  have he : (integratedReferenceRows p spatialOnTangents markOnOther).det =
      -(p.S0^2)*(actualResponse p).det := by
    rw [integratedReferenceRows,hST,hM,hzero,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one,mul_one,tangentGram_diagonal p h,Matrix.det_diagonal]
    simp [Fin.prod_univ_succ]
  have hS : p.S0≠0 := by
    intro h'
    have hb := h.radius
    rw [h',zero_pow (by decide : (2:ℕ)≠0),zero_sub] at hb
    nlinarith
  refine ⟨he,?_⟩
  rw [he]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hS))
    (actual_six_spatial_determinant p h.dpos h.radius h.κpos h.k_ne h.θpos h.θπ h.apos h.bpos h.mix)

end Twelve

#print axioms unboosted_arc_isometry
#print axioms reads_are_pairings
#print axioms tangentGram_diagonal
#print axioms actual_six_normal_tangent_rows
#print axioms actual_mark_normal_tangent_rows
#print axioms actual_slip_compact_column_zero
#print axioms actual_slip_lab_column_zero
#print axioms constant_phase_spatial_metric
#print axioms actual_mark_spatial_columns_zero
#print axioms literal_P_covector
#print axioms actual_slip_area_mark_zero
#print axioms actual_independent_mark_readings
#print axioms actual_twelve_reference_rows

end
end SAQG.Quantum.MaterialTwelveRows

