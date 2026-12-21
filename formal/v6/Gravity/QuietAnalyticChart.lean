import Gravity.QuietAnalyticMeridian
import Quantum.CompactBody

/-! §9: a common real analytic moving-coordinate forward field at the
actual quiet reference, not a family of asserted Taylor fields. -/
open Matrix NormedSpace Set
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Quantum.CompactReference
noncomputable section
set_option maxHeartbeats 650000
set_option linter.constructorNameAsVariable false

structure ChartParameters where
  κ : ℝ
  k : ℝ
  θ : ℝ
  S0 : ℝ
  d : ℝ
  a : ℝ
  b : ℝ
  η : ℝ

abbrev Spacetime := ℝ × ℝ × ℝ × ℝ
abbrev FieldOffsets := Fin 13 → ℝ
abbrev MovingInput := Spacetime × FieldOffsets
abbrev LaboratoryCompact := ℝ × ℝ × ℝ × ℝ × ℝ × M3

def ct (q : MovingInput) : ℝ := q.1.1
def cx (q : MovingInput) : ℝ := q.1.2.1
def cz (q : MovingInput) : ℝ := q.1.2.2.1
def cy (q : MovingInput) : ℝ := q.1.2.2.2

def tSource (p : ChartParameters) (q : MovingInput) : ℝ :=
  Real.cosh p.η*ct q+Real.sinh p.η*
    (p.b*cz q-p.a*((f p.S0 p.d (cx q)+Z p.S0 p.d (cx q))/Real.sqrt 2))

def arcSource (p : ChartParameters) (q : MovingInput) : ℝ :=
  Real.sinh p.η*ct q+Real.cosh p.η*
    (p.b*cz q-p.a*((f p.S0 p.d (cx q)+Z p.S0 p.d (cx q))/Real.sqrt 2))

def centralSource (p : ChartParameters) (q : MovingInput) : ℝ :=
  (Z p.S0 p.d (cx q)-f p.S0 p.d (cx q))/Real.sqrt 2

def axialSource (p : ChartParameters) (q : MovingInput) : ℝ :=
  cz q+p.b*((f p.S0 p.d (cx q)+Z p.S0 p.d (cx q))/Real.sqrt 2)/p.a

def offBasis1 : M3 := !![0,0,1;0,0,0;-1,0,0]
def offBasis2 : M3 := !![0,0,Complex.I;0,0,0;Complex.I,0,0]
def offBasis3 : M3 := !![0,0,0;0,0,1;0,-1,0]
def offBasis4 : M3 := !![0,0,0;0,0,Complex.I;0,Complex.I,0]

/-- Four real off-block directions, bundled in the actual matrix norm. -/
def offOffset (q : MovingInput) : M3 :=
  q.2 5 • offBasis1+q.2 6 • offBasis2+q.2 7 • offBasis3+q.2 8 • offBasis4

def movingRegisteredCompact (κ k y : ℝ) (R : M3) (Zc zbar θ χ : ℝ) : M3 :=
  P0 y * exp R * E (T0 κ) Zc * G (k*zbar+χ) θ (k*zbar-χ)

def movingActualField (p : ChartParameters) (q : MovingInput) : LaboratoryCompact :=
  let T := tSource p q+q.2 0
  let ell := arcSource p q+q.2 1
  let Rarc := 1+q.2 2
  let r := B p.S0 p.d (cx q)+q.2 3
  let φ := cy q+q.2 4
  let Zc := centralSource p q+q.2 9
  let zbar := axialSource p q+q.2 10
  let θ := p.θ+q.2 11
  let χ := q.2 12
  (T,Rarc*Real.cos ell,2+Rarc*Real.sin ell,r*Real.cos φ,r*Real.sin φ,
    movingRegisteredCompact p.κ p.k (cy q) (offOffset q) Zc zbar θ χ)

private theorem E_analytic_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {q : H} {f : H → ℝ} (X : M3) (hf : AnalyticAt ℝ f q) :
    AnalyticAt ℝ (fun v => E X (f v)) q := by
  have hm : AnalyticAt ℝ (fun v : H => f v • X) q :=
    hf.smul (analyticAt_const : AnalyticAt ℝ (fun _ : H => X) q)
  exact AnalyticAt.comp (f:=fun v : H => f v • X)
    (NormedSpace.exp_analytic (𝕂:=ℝ) (f q • X)) hm

theorem registered_compact_analytic {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {q : H} (κ k : ℝ) {y Zc zbar θ χ : H→ℝ} {R : H→M3}
    (hy : AnalyticAt ℝ y q) (hR : AnalyticAt ℝ R q)
    (hZ : AnalyticAt ℝ Zc q) (hz : AnalyticAt ℝ zbar q)
    (hθ : AnalyticAt ℝ θ q) (hχ : AnalyticAt ℝ χ q) :
    AnalyticAt ℝ (fun v => movingRegisteredCompact κ k (y v) (R v) (Zc v) (zbar v) (θ v) (χ v)) q := by
  have hp : AnalyticAt ℝ (fun v => P0 (y v)) q :=
    (E_analytic_comp Q hy).mul (E_analytic_comp t3 hy.neg)
  have hRexp : AnalyticAt ℝ (fun v => exp (R v)) q :=
    (NormedSpace.exp_analytic (𝕂:=ℝ) (R q)).comp hR
  have hkz : AnalyticAt ℝ (fun v => k*zbar v) q :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : H => k) q).mul hz
  have hα := E_analytic_comp t3 (hkz.add hχ)
  have hβ := E_analytic_comp t2 hθ
  have hγ := E_analytic_comp t3 (hkz.sub hχ)
  exact (((hp.mul hRexp).mul (E_analytic_comp (T0 κ) hZ)).mul ((hα.mul hβ).mul hγ))

private theorem t_analytic (q : MovingInput) : AnalyticAt ℝ ct q := by
  exact analyticAt_fst.comp analyticAt_fst
private theorem x_analytic (q : MovingInput) : AnalyticAt ℝ cx q := by
  exact analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
private theorem z_analytic (q : MovingInput) : AnalyticAt ℝ cz q := by
  exact analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
private theorem y_analytic (q : MovingInput) : AnalyticAt ℝ cy q := by
  exact analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
private theorem offset_analytic (q : MovingInput) (i : Fin 13) :
    AnalyticAt ℝ (fun r : MovingInput => r.2 i) q :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) i).analyticAt _).comp analyticAt_snd
private theorem off_analytic (q : MovingInput) : AnalyticAt ℝ offOffset q := by
  unfold offOffset
  exact ((((offset_analytic q 5).smul analyticAt_const).add
    ((offset_analytic q 6).smul analyticAt_const)).add
    ((offset_analytic q 7).smul analyticAt_const)).add ((offset_analytic q 8).smul analyticAt_const)

theorem moving_actual_field_analytic (p : ChartParameters) (r₀ : ℝ)
    (hr₀ : 0<r₀) (hd : p.d≠0)
    (hTube : ∀ u∈Ioo (-r₀) r₀,
      0<S p.S0 u^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (q : MovingInput) (hq : cx q∈Ioo (-r₀) r₀) :
    AnalyticAt ℝ (movingActualField p) q := by
  have hB₀ := real_meridian_B_analytic p.S0 p.d (cx q) (hTube _ hq).1
  have hBb : AnalyticAt ℝ (fun u => B p.S0 p.d (cx u)) q := hB₀.comp (x_analytic q)
  have hFb : AnalyticAt ℝ (fun u => f p.S0 p.d (cx u)) q := by
    exact (((hB₀.pow 2).sub analyticAt_const).div_const).comp (x_analytic q)
  have hZb : AnalyticAt ℝ (fun u => Z p.S0 p.d (cx u)) q :=
    (real_meridian_Z_analytic_at p.S0 p.d r₀ (cx q) hd hr₀ hq hTube).comp (x_analytic q)
  have hfs : AnalyticAt ℝ (fun u => (f p.S0 p.d (cx u)+Z p.S0 p.d (cx u))/Real.sqrt 2) q :=
    (hFb.add hZb).div_const
  have hz0 : AnalyticAt ℝ (fun u => p.b*cz u-p.a*((f p.S0 p.d (cx u)+
      Z p.S0 p.d (cx u))/Real.sqrt 2)) q :=
    (analyticAt_const.mul (z_analytic q)).sub (analyticAt_const.mul hfs)
  have hT : AnalyticAt ℝ (fun u => tSource p u+u.2 0) q :=
    ((analyticAt_const.mul (t_analytic q)).add (analyticAt_const.mul hz0)).add (offset_analytic q 0)
  have hell : AnalyticAt ℝ (fun u => arcSource p u+u.2 1) q :=
    ((analyticAt_const.mul (t_analytic q)).add (analyticAt_const.mul hz0)).add (offset_analytic q 1)
  have hR : AnalyticAt ℝ (fun u : MovingInput => 1+u.2 2) q :=
    analyticAt_const.add (offset_analytic q 2)
  have hϕ := (y_analytic q).add (offset_analytic q 4)
  have hr := hBb.add (offset_analytic q 3)
  have hZ : AnalyticAt ℝ (fun u => centralSource p u+u.2 9) q :=
    ((hZb.sub hFb).div_const).add (offset_analytic q 9)
  have hz : AnalyticAt ℝ (fun u => axialSource p u+u.2 10) q :=
    ((z_analytic q).add ((analyticAt_const.mul hfs).div_const)).add (offset_analytic q 10)
  have hθ : AnalyticAt ℝ (fun u : MovingInput => p.θ+u.2 11) q :=
    analyticAt_const.add (offset_analytic q 11)
  have hu := registered_compact_analytic p.κ p.k (y_analytic q) (off_analytic q)
    hZ hz hθ (offset_analytic q 12)
  exact hT.prod ((hR.mul (Real.analyticAt_cos.comp hell)).prod
    ((analyticAt_const.add (hR.mul (Real.analyticAt_sin.comp hell))).prod
      ((hr.mul (Real.analyticAt_cos.comp hϕ)).prod
        ((hr.mul (Real.analyticAt_sin.comp hϕ)).prod hu))))

/-- With the thirteen offsets zero the compact field is the exact reference
operator P₀ e^(Zc T₀) G, not a separately posited line element. -/
theorem zero_offsets_actual_compact (p : ChartParameters) (q : Spacetime) :
    (movingActualField p (q,0)).2.2.2.2.2 =
      referenceCompact p.κ p.k (cy (q,0)) (centralSource p (q,0))
        (axialSource p (q,0)) p.θ 0 := by
  simp [movingActualField,referenceCompact,movingRegisteredCompact,offOffset]

theorem moving_actual_field_analytic_tube (p : ChartParameters) (hd : p.d≠0)
    (hh : 0<p.S0^2-p.d^2) :
    ∃ R>0, AnalyticOnNhd ℝ (movingActualField p) {q | cx q ∈ Ioo (-R) R} := by
  obtain ⟨R,hR,h⟩ := meridian_tube_exists p.S0 p.d hh
  refine ⟨R,hR,?_⟩
  intro q hq
  exact moving_actual_field_analytic p R hR hd h q hq

#print axioms registered_compact_analytic
#print axioms moving_actual_field_analytic
#print axioms zero_offsets_actual_compact
#print axioms moving_actual_field_analytic_tube

end
end SAQG.Sections.Gravity.QuietAnalyticChart

