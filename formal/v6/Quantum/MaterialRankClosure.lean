import Quantum.MaterialExtrinsic

/-! §9: the six actually differentiated spatial directions and the strict
arbitrary-optical-ratio second-harmonic leading minor. -/
open Matrix
open scoped Matrix BigOperators
namespace SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 500000

section ActualSix

structure Reference where
  S0 : ℝ
  d : ℝ
  κ : ℝ
  k : ℝ
  θ : ℝ
  a : ℝ
  b : ℝ
  η : ℝ
  y : ℝ

def meridianColumn (p : Reference) (db df : ℝ) : Fin 6 → ℝ :=
  ![deriv (fun ε : ℝ => (Z₁ p.S0 p.d 0+ε*deriv (normalMeridianZ p.S0 p.d db df) 0)^2) 0,
     deriv (fun ε : ℝ => (B p.S0 p.d 0+ε*db)^2+p.d^2) 0,0,0,0,0]

private def offX (p : Reference) (R : M3) (ε : ℝ) : M3 :=
  tangentX p.κ p.k p.θ p.S0 p.d p.a p.b R ε p.y
private def offY (p : Reference) (R : M3) (ε : ℝ) : M3 :=
  tangentY p.κ p.k p.θ p.S0 p.d p.a p.b R ε p.y
private def offZ (p : Reference) (R : M3) (ε : ℝ) : M3 :=
  tangentZ p.κ p.k p.θ p.S0 p.d p.a p.b R ε p.y

def compactColumn (p : Reference) (R : M3) : Fin 6 → ℝ :=
  ![deriv (fun ε : ℝ => pair p.κ (offX p R ε) (offX p R ε)) 0,
    deriv (fun ε : ℝ => pair p.κ (offY p R ε) (offY p R ε)) 0,
    deriv (fun ε : ℝ => pair p.κ (offX p R ε) (offY p R ε)) 0,
    deriv (fun ε : ℝ => pair p.κ (offZ p R ε) (offY p R ε)) 0,
    deriv (fun ε : ℝ => pair p.κ (offZ p R ε) (offZ p R ε)) 0,
    deriv (fun ε : ℝ => pair p.κ (offZ p R ε) (offX p R ε)) 0]

def widthRateProducts (p : Reference) : Fin 6 → ℝ :=
  let wx := xWidth p.a p.η
  let wz := bWidth p.b p.η
  ![wx^2,0,0,0,wz^2,wz*wx]

def latRateProducts (p : Reference) : Fin 6 → ℝ :=
  let l := shearRate p.a p.b
  ![l^2,0,0,0,1,l]

def widthColumn (p : Reference) (i : Fin 6) : ℝ :=
  deriv (fun ε : ℝ =>
    ((((1+ε)*(-Real.sin 0))^2+((1+ε)*Real.cos 0)^2))*widthRateProducts p i) 0

def latitudeColumn (p : Reference) (i : Fin 6) : ℝ :=
  deriv (fun ε : ℝ => (p.κ*p.k^2*(1+Real.cos (p.θ+ε)))*latRateProducts p i) 0

def actualResponse (p : Reference) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => (![meridianColumn p 1 0,meridianColumn p 0 1,compactColumn p testC,
    compactColumn p testZ,widthColumn p,latitudeColumn p] : Fin 6 → Fin 6 → ℝ) j i

theorem meridianColumn_eq (p : Reference) (db df : ℝ) (hd : 0<p.d) (hB : 0<p.S0^2-p.d^2) :
    meridianColumn p db df = ![db/B p.S0 p.d 0+df/p.d,2*B p.S0 p.d 0*db,0,0,0,0] := by
  have hS : p.S0 ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ)≠0),zero_sub] at hB
    nlinarith
  obtain ⟨hx,hy⟩ := native_meridian_metric_variations p.S0 p.d db df hS hd.ne' hB
  rw [meridianColumn,hx.deriv,hy.deriv]

theorem compactColumn_eq (p : Reference) (R : M3) (hd : 0<p.d) (hB : 0<p.S0^2-p.d^2)
    (hR : Off R) :
    compactColumn p R =
      ![0,-2*pair p.κ (opVelocity J p.y) (transported R p.y),
        pair p.κ (bracket (Kx p.κ p.k p.θ (shearRate p.a p.b)) (J p.y)) (transported R p.y),
        pair p.κ (bracket (Kz p.k p.θ) (J p.y)) (transported R p.y),0,0] := by
  obtain ⟨hx, hz, hyy⟩ := off_normal_native_metric p.κ p.k p.θ p.S0 p.d p.a p.b R p.y hd.ne' hB hR
  have hx0 := hx.deriv
  change deriv (fun ε => pair p.κ (offX p R ε) (offY p R ε)) 0 = _ at hx0
  have hz0 := hz.deriv
  change deriv (fun ε => pair p.κ (offZ p R ε) (offY p R ε)) 0 = _ at hz0
  have hy0 := hyy.deriv
  change deriv (fun ε => pair p.κ (offY p R ε) (offY p R ε)) 0 = _ at hy0
  rw [compactColumn,hx0,hz0,hy0]
  have hxc (ε : ℝ) : offX p R ε =
       GInv 0 p.θ 0*Kx p.κ p.k p.θ (shearRate p.a p.b)*G 0 p.θ 0 :=
    (actual_transverse_currents p.κ p.k p.θ p.S0 p.d p.a p.b R ε p.y hd.ne' hB).1
  have hzc (ε : ℝ) : offZ p R ε=GInv 0 p.θ 0*Kz p.k p.θ*G 0 p.θ 0 :=
    (actual_transverse_currents p.κ p.k p.θ p.S0 p.d p.a p.b R ε p.y hd.ne' hB).2
  simp only [hxc,hzc,deriv_const]

theorem explicit_compact_columns (p : Reference) (hd : 0<p.d) (hB : 0<p.S0^2-p.d^2) :
    compactColumn p testC =
      ![0,0,xyc p.κ p.k p.θ (shearRate p.a p.b) p.y,zyc p.κ p.k p.θ p.y,0,0] ∧
    compactColumn p testZ =
      ![0,-3*p.κ/2,xyz p.κ p.k p.θ (shearRate p.a p.b) p.y,zyz p.κ p.k p.θ p.y,0,0] := by
  obtain ⟨hC,hZ⟩ := actual_compact_yy_test_rows p.κ p.k p.θ p.S0 p.d p.a p.b p.y hd.ne' hB
  have hc := (off_normal_native_metric p.κ p.k p.θ p.S0 p.d p.a p.b testC p.y
    hd.ne' hB (test_Rc_off _ _)).2.2.unique hC
  have hz := (off_normal_native_metric p.κ p.k p.θ p.S0 p.d p.a p.b testZ p.y
    hd.ne' hB (test_Rz_off _ _)).2.2.unique hZ
  rw [compactColumn_eq p testC hd hB (test_Rc_off _ _),compactColumn_eq p testZ hd hB (test_Rz_off _ _),
    hc,hz,transported_testC,transported_testZ]
  exact ⟨rfl,rfl⟩

theorem actualResponse_entries (p : Reference) (hd : 0<p.d) (hB : 0<p.S0^2-p.d^2) :
    actualResponse p=spatialResponse (B p.S0 p.d 0) p.d p.κ p.k p.θ p.a p.b p.η p.y 0 (-3*p.κ/2) := by
  obtain ⟨hc,hz⟩ := explicit_compact_columns p hd hB
  have hw : widthColumn p = fun i => widthScale*widthRateProducts p i := by
    funext i
    exact ((actual_width_normal_derivative 0).mul_const (widthRateProducts p i)).deriv
  have hl : latitudeColumn p = fun i => latScale p.κ p.k p.θ*latRateProducts p i := by
    funext i
    exact ((actual_latitude_derivative p.κ p.k p.θ).mul_const (latRateProducts p i)).deriv
  ext i j
  fin_cases j <;> fin_cases i <;>
    simp [actualResponse,spatialResponse,meridianColumn_eq p _ _ hd hB,hc,hz,hw,hl,
      widthRateProducts,latRateProducts,mul_assoc]

/-- Rank of the six actually differentiated columns, not independent imposed
off-block row readings. Requires the manuscript reference parameter ranges. -/
theorem actual_six_spatial_determinant (p : Reference) (hd : 0<p.d) (hB : 0<p.S0^2-p.d^2)
    (hκ : 0<p.κ) (hk : p.k≠0) (hθ : 0<p.θ) (hθπ : p.θ<Real.pi)
    (ha : 0<p.a) (hb : 0<p.b) (hab : p.a^2+p.b^2=1) :
    (actualResponse p).det ≠ 0 := by
  rw [actualResponse_entries p hd hB]
  exact six_native_spatial_rows_det_ne p.S0 p.d p.κ p.k p.θ p.a p.b p.η p.y 0 (-3*p.κ/2)
    hd hB hκ hk hθ hθπ ha hb hab

end ActualSix

section NormalizedHarmonic

def opticalDen (s r : ℝ) : ℝ := (1-s)^2+s*r^2
def normalizedC1 (s r : ℝ) : ℝ := -(2*r^2)/opticalDen s r
def normalizedC2 (s r w : ℝ) : ℝ := Real.sqrt 3*(1-s)*r*w/(4*opticalDen s r)

private theorem opticalDen_pos (s r : ℝ) (hs : 0<s) (hs1 : s<1) : 0<opticalDen s r := by
  unfold opticalDen
  have hp : 0<1-s := sub_pos.mpr hs1
  positivity

theorem normalized_projection_bounds (s r w : ℝ) (hs : 0<s) (hs1 : s<1)
    (hr : |r|≤1/2) (hw : |w|≤1) :
    |normalizedC1 s r|≤32/15 ∧ |normalizedC2 s r w|≤Real.sqrt 3/4 := by
  have hD := opticalDen_pos s r hs hs1
  have hsP : 0<1-s := sub_pos.mpr hs1
  have hrr : r^2≤1/4 := by
    have ⟨hl,hu⟩ := abs_le.mp hr
    nlinarith [mul_nonneg (show 0≤r+1/2 by linarith) (show 0≤1/2-r by linarith)]
  constructor
  · have hden : 0 < 4*(1-s)^2+s := by positivity
    have hstep : 2*r^2/opticalDen s r ≤ 2/(4*(1-s)^2+s) := by
      apply (div_le_div_iff₀ hD hden).2
      unfold opticalDen
      nlinarith [mul_nonneg (sq_nonneg (1-s)) (show 0≤1-4*r^2 by linarith)]
    have hcap : 2/(4*(1-s)^2+s)≤32/15 := by
      apply (div_le_iff₀ hden).2
      nlinarith [sq_nonneg (2*(s-7/8))]
    have hh : 0≤2*r^2/opticalDen s r := by positivity
    rw [normalizedC1,neg_div,abs_neg,abs_of_nonneg hh]
    exact hstep.trans hcap
  · have hD' : (1-s)*|r| ≤ opticalDen s r := by
      by_cases hhalf : s≤1/2
      · have hr' : |r|≤1-s := by linarith
        calc
          (1-s)*|r| ≤ (1-s)*(1-s) := mul_le_mul_of_nonneg_left hr' hsP.le
          _ ≤ opticalDen s r := by unfold opticalDen; nlinarith [mul_nonneg hs.le (sq_nonneg r)]
      · have he : |r|^2=r^2 := sq_abs r
        have hp : 0 ≤ (s-1/4)*|r|^2 := mul_nonneg (by linarith) (sq_nonneg _)
        unfold opticalDen
        nlinarith [sq_nonneg (1-s-|r|/2)]
    unfold normalizedC2
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg 3),
      abs_of_pos hsP,abs_of_pos (show 0<4*opticalDen s r by positivity)]
    apply (div_le_iff₀ (by positivity : 0<4*opticalDen s r)).2
    have h1 : Real.sqrt 3*(1-s)*|r| *|w| ≤ Real.sqrt 3*(1-s)*|r| := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hw (show 0≤Real.sqrt 3*(1-s)*|r| by positivity)
    have h2 := mul_le_mul_of_nonneg_left hD' (Real.sqrt_nonneg 3)
    calc
      _ ≤ Real.sqrt 3*(1-s)*|r| := h1
      _ = Real.sqrt 3*((1-s)*|r|) := by ring
      _ ≤ Real.sqrt 3*opticalDen s r := h2
      _ = Real.sqrt 3/4*(4*opticalDen s r) := by ring

def launch (α x y : ℝ) : ℝ := (1+α*x)*Real.cos (2*y)/2
def launchY (α x y : ℝ) : ℝ := -(1+α*x)*Real.sin (2*y)

theorem actual_second_harmonic_angular_rate (α x y : ℝ) :
    HasDerivAt (launch α x) (launchY α x y) y := by
  have h := (((hasDerivAt_id y).const_mul 2).cos.const_mul (1+α*x)).div_const 2
  convert h using 1
  · exact funext fun _ => rfl
  · simp [launchY]
    ring

theorem actual_launch_derivatives (α y : ℝ) :
    HasDerivAt (fun x => launch α x y) (α*Real.cos (2*y)/2) 0 ∧
    HasDerivAt (fun x => -launchY α x y) (α*Real.sin (2*y)) 0 ∧
    HasDerivAt (launchY α 0) (-2*Real.cos (2*y)) y := by
  constructor
  · simpa [launch] using ((((hasDerivAt_id (0:ℝ)).const_mul α).const_add 1).mul_const
      (Real.cos (2*y))).div_const 2
  constructor
  · have hh := (((hasDerivAt_id (0:ℝ)).const_mul α).const_add 1).mul_const (Real.sin (2*y))
    have hfun : (fun x : ℝ => -launchY α x y) = (fun x => (1+α*x)*Real.sin (2*y)) := by
      funext x
      unfold launchY
      ring
    rw [hfun]
    simpa only [id_eq,mul_one] using hh
  · have hh := (((hasDerivAt_id y).const_mul 2).sin).fun_neg
    have hfun : launchY α 0 = fun t : ℝ => -Real.sin (2*t) := by
      funext t
      simp [launchY]
    rw [hfun]
    simpa only [id_eq,mul_one,one_mul,neg_mul,mul_comm] using hh

def nativeLeadingMatrix (α c₁ c₂ η y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![deriv (fun x => launch α x y) 0/α,0,launchY α 0 y;
     deriv (fun x => -launchY α x y) 0/α,0,
       -deriv (launchY α 0) y+c₁*launch α 0 y-c₂*launchY α 0 y;
     0,1,η]

def harmonicMinor (c₁ c₂ y : ℝ) : ℝ :=
  1+c₁/4*Real.cos (2*y)^2+c₂/2*Real.sin (2*y)*Real.cos (2*y)

theorem actual_second_harmonic_minor (α c₁ c₂ η y : ℝ) (ha : α≠0) :
    -(nativeLeadingMatrix α c₁ c₂ η y).det=harmonicMinor c₁ c₂ y := by
  obtain ⟨hx,hxy,hyy⟩ := actual_launch_derivatives α y
  rw [nativeLeadingMatrix,Matrix.det_fin_three,hx.deriv,hxy.deriv,hyy.deriv]
  simp [launch,launchY,harmonicMinor]
  field_simp [ha]
  nlinarith [Real.sin_sq_add_cos_sq (2*y)]

theorem second_harmonic_strict_bound (c₁ c₂ y : ℝ)
    (h₁ : |c₁|≤32/15) (h₂ : |c₂|≤Real.sqrt 3/4) :
    0<7/15-Real.sqrt 3/16 ∧ 7/15-Real.sqrt 3/16≤harmonicMinor c₁ c₂ y := by
  let C := Real.cos (2*y)
  let S := Real.sin (2*y)
  have hunit : S^2+C^2=1 := Real.sin_sq_add_cos_sq _
  have hCs : C^2≤1 := by nlinarith [sq_nonneg S]
  have hsc : |S*C|≤1/2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (S+C)],by nlinarith [sq_nonneg (S-C)]⟩
  have hp : -(32/15:ℝ) ≤ c₁ := (abs_le.mp h₁).1
  have hco : -(32/15:ℝ)*1 ≤ c₁*C^2 := by
    calc
      -(32/15:ℝ)*1 ≤ -(32/15:ℝ)*C^2 :=
        mul_le_mul_of_nonpos_left hCs (by norm_num)
      _ ≤ c₁*C^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg C)
  have hmult : |c₂*(S*C)|≤Real.sqrt 3/8 := by
    rw [abs_mul]
    calc
      |c₂| *|S*C| ≤ (Real.sqrt 3/4)*(1/2) :=
        mul_le_mul h₂ hsc (abs_nonneg _) (by positivity)
      _ = Real.sqrt 3/8 := by ring
  have hmult' := (abs_le.mp hmult).1
  constructor
  · have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hp2 : Real.sqrt 3≤2 := by nlinarith [Real.sqrt_nonneg 3]
    linarith
  · unfold harmonicMinor
    change 7/15-Real.sqrt 3/16≤1+c₁/4*C^2+c₂/2*S*C
    nlinarith only [hco,hmult']

end NormalizedHarmonic


section Physical

def radiusSq (S d : ℝ) : ℝ := S^2-d^2
def transverseNormSq (S d A : ℝ) : ℝ := 1+S^2*A^2/radiusSq S d^2

def physicalC1 (S d A : ℝ) : ℝ :=
  -2*S^4*A^2/(d^2*radiusSq S d^2*transverseNormSq S d A)

def physicalC2 (S d A m : ℝ) : ℝ :=
  S^2*A*m/(2*radiusSq S d*transverseNormSq S d A)

private theorem normSq_pos (S d A : ℝ) : 0<transverseNormSq S d A := by
  unfold transverseNormSq
  positivity

theorem physical_optical_normalization (S d κ A m : ℝ) (hS : 0<S) (hd : 0<d)
    (hκ : 0<κ) (hbd : 0<S^2-d^2) (hdκ : d^2=3*κ/2) :
    let s := d^2/S^2
    let r := A/d
    let w := m*Real.sqrt (2*κ)
    opticalDen s r=radiusSq S d^2*transverseNormSq S d A/S^4 ∧
      physicalC1 S d A=normalizedC1 s r ∧ physicalC2 S d A m=normalizedC2 s r w := by
  dsimp only
  have hB : 0<radiusSq S d := hbd
  have hN := normSq_pos S d A
  have hden : opticalDen (d^2/S^2) (A/d)=radiusSq S d^2*transverseNormSq S d A/S^4 := by
    unfold opticalDen transverseNormSq radiusSq
    field_simp [hS.ne',hd.ne',hbd.ne']
  have hs3 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hsκ : (Real.sqrt (2*κ))^2=2*κ := Real.sq_sqrt (by positivity)
  have hroot : d=Real.sqrt 3*Real.sqrt (2*κ)/2 := by
    have he : d^2=(Real.sqrt 3*Real.sqrt (2*κ)/2)^2 := by
      rw [div_pow,mul_pow,hs3,hsκ,hdκ]
      ring
    exact (sq_eq_sq₀ hd.le (by positivity)).mp he
  have hscale : 1-d^2/S^2=radiusSq S d/S^2 := by
    unfold radiusSq
    field_simp [hS.ne']
  refine ⟨hden,?_,?_⟩
  · rw [physicalC1,normalizedC1,hden]
    field_simp [hS.ne',hd.ne',hB.ne',hN.ne']
  · have he : physicalC2 S d A m =
        d*m*((1-d^2/S^2)*(A/d))/(2*opticalDen (d^2/S^2) (A/d)) := by
      rw [physicalC2,hden,hscale]
      field_simp [hS.ne',hd.ne',hB.ne',hN.ne']
    rw [he,normalizedC2]
    conv_lhs => arg 1; arg 1; arg 1; rw [hroot]
    ring

/-- The two physical scalar bounds, from the source normalization and the
assumed geometric component estimates |A|≤d/2, |m|≤1/√(2κ). The assumptions
are bounds on actual projection data, not the conclusion or a minor bound. -/
theorem physical_projection_bounds (S d κ A m : ℝ) (hS : 0<S) (hd : 0<d)
    (hκ : 0<κ) (hB : 0<S^2-d^2) (hdκ : d^2=3*κ/2)
    (hA : |A|≤d/2) (hm : |m|≤1/Real.sqrt (2*κ)) :
    |physicalC1 S d A|≤32/15 ∧ |physicalC2 S d A m|≤Real.sqrt 3/4 := by
  obtain ⟨_,hc1,hc2⟩ := physical_optical_normalization S d κ A m hS hd hκ hB hdκ
  have hs : 0<d^2/S^2 := by positivity
  have hs1 : d^2/S^2<1 := by
    apply (div_lt_iff₀ (by positivity : 0<S^2)).2
    linarith
  have hA' : |A/d|≤1/2 := by
    rw [abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).2
    nlinarith
  have hm' : |m*Real.sqrt (2*κ)|≤1 := by
    have hh : 0<Real.sqrt (2*κ) := by positivity
    rw [abs_mul,abs_of_pos hh]
    exact (le_div_iff₀ hh).mp hm
  rw [hc1,hc2]
  exact normalized_projection_bounds _ _ _ hs hs1 hA' hm'

/-- Actual second-harmonic source leading matrix, at every angle and every
fixed physical optical ratio, with the manuscript's exact uniform lower bound.
No uniform bounds on transverse gradients or analytic histories are claimed. -/
theorem physical_second_harmonic_rank (S d κ A m α η y : ℝ) (hS : 0<S) (hd : 0<d)
    (hκ : 0<κ) (hB : 0<S^2-d^2) (hdκ : d^2=3*κ/2)
    (hA : |A|≤d/2) (hm : |m|≤1/Real.sqrt (2*κ)) (hα : α≠0) :
    0<7/15-Real.sqrt 3/16 ∧
    7/15-Real.sqrt 3/16≤-(nativeLeadingMatrix α (physicalC1 S d A) (physicalC2 S d A m) η y).det := by
  obtain ⟨hc1,hc2⟩ := physical_projection_bounds S d κ A m hS hd hκ hB hdκ hA hm
  rw [actual_second_harmonic_minor _ _ _ _ _ hα]
  exact second_harmonic_strict_bound _ _ _ hc1 hc2

end Physical

#print axioms compactColumn_eq
#print axioms explicit_compact_columns
#print axioms actualResponse_entries
#print axioms actual_six_spatial_determinant
#print axioms normalized_projection_bounds
#print axioms actual_second_harmonic_angular_rate
#print axioms actual_launch_derivatives
#print axioms actual_second_harmonic_minor
#print axioms second_harmonic_strict_bound
#print axioms physical_optical_normalization
#print axioms physical_projection_bounds
#print axioms physical_second_harmonic_rank

end
end SAQG.Quantum.MaterialRankClosure

