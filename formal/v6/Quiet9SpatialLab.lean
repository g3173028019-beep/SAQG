import Quiet9

/-! Actual laboratory components of the six quiet spatial second forms. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] movingLaboratory movingU movingInv


def F2 (p : ChartParameters) : ℝ := (-1/(2*p.d))/Real.sqrt 2

def grid (x z y : ℝ) : MovingInput := ((0,x,z,y),0)

theorem dx (x y : ℝ) : HasDerivAt (fun s => grid s 0 y) d1 x :=
  ((hasDerivAt_const x (0:ℝ)).prodMk
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x ((0,y):ℝ×ℝ)))).prodMk
      (hasDerivAt_const x (0:FieldOffsets))

theorem dz (z y : ℝ) : HasDerivAt (fun s => grid 0 s y) d2 z :=
  ((hasDerivAt_const z (0:ℝ)).prodMk ((hasDerivAt_const z (0:ℝ)).prodMk
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z y)))).prodMk
      (hasDerivAt_const z (0:FieldOffsets))

theorem dy (x z y : ℝ) : HasDerivAt (grid x z) d3 y :=
  ((hasDerivAt_const y (0:ℝ)).prodMk ((hasDerivAt_const y x).prodMk
    ((hasDerivAt_const y z).prodMk (hasDerivAt_id' y)))).prodMk
      (hasDerivAt_const y (0:FieldOffsets))

def gridPhase (p : ChartParameters) (x z : ℝ) : ℝ :=
  Real.cosh p.η*(p.b*z-p.a*F p x)

theorem grid_lab (p : ChartParameters) (x z y : ℝ) :
    movingLaboratory p (grid x z y) =
      ![Real.sinh p.η*(p.b*z-p.a*F p x),Real.cos (gridPhase p x z),
        2+Real.sin (gridPhase p x z),
        B p.S0 p.d x*Real.cos y,B p.S0 p.d x*Real.sin y] := by
  simp [movingLaboratory,movingActualField,grid,tSource,arcSource,ct,cx,cz,cy,gridPhase,F]

def labRate (p : ChartParameters) (u : MovingInput) (q : MovingInput) : Laboratory :=
  (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) u q).1

private theorem read_lab (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2)
    (u a : MovingInput) (g : ℝ → MovingInput) (s : ℝ)
    (h : g s = temporalQuietRing 0 y) (hg : HasDerivAt g u s)
    (candidate : ℝ → Laboratory) (A : Laboratory)
    (e : ∀ᶠ b in 𝓝 s, labRate p a (g b) = candidate b)
    (D : ∀ i, HasDerivAt (fun b => candidate b i) (A i) s) :
    (form p y u a).1 = A := by
  have H := analytic_z p y 0 hd hh
  have V := targetVelocity_analytic H.lab H.compact H.inverse a
  funext i
  have L := (V.1 i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq s hg h.symm
  exact L.unique ((D i).congr_of_eventuallyEq (e.mono fun b hb => congrFun hb i))

private theorem grid_nhd (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    ∀ᶠ x in 𝓝 (0:ℝ),
      AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (grid x 0 y) := by
  exact (dx 0 y).continuousAt.tendsto.eventually (analytic_z p y 0 hd hh).eventually

def yLab (p : ChartParameters) (x y : ℝ) : Laboratory :=
  ![0,0,0,-B p.S0 p.d x*Real.sin y,B p.S0 p.d x*Real.cos y]

theorem y_rate (p : ChartParameters) (x z y : ℝ)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (grid x z y)) :
    labRate p d3 (grid x z y) = yLab p x y := by
  funext i
  have D := (h.lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq y (dy x z y) rfl
  simp only [Function.comp_def,grid_lab] at D
  apply D.unique
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simpa [yLab] using (Real.hasDerivAt_cos y).const_mul (B p.S0 p.d x)
  · exact (Real.hasDerivAt_sin y).const_mul _

theorem lab_yy (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d3 d3).1 = ![0,0,0,-B p.S0 p.d 0*Real.cos y,-B p.S0 p.d 0*Real.sin y] := by
  apply read_lab p y hd hh d3 d3 (grid 0 0) y rfl (dy 0 0 y) (yLab p 0)
  · exact Eventually.of_forall fun t => y_rate p 0 0 t (analytic_z p t 0 hd hh)
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact (Real.hasDerivAt_sin y).const_mul _
  · simpa [yLab] using (Real.hasDerivAt_cos y).const_mul (B p.S0 p.d 0)

theorem lab_yx (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d3 d1).1 = 0 := by
  rw [symm p y hd hh]
  apply read_lab p y hd hh d1 d3 (fun x => grid x 0 y) 0 rfl (dx 0 y) (fun x => yLab p x y)
  · exact (grid_nhd p y hd hh).mono fun x h => y_rate p x 0 y h
  intro i
  have hB := (source_rates p hd hh).2.2
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · simpa [yLab] using hB.neg.mul_const (Real.sin y)
  · simpa [yLab] using hB.mul_const (Real.cos y)

theorem lab_yz (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d3 d2).1 = 0 := by
  rw [symm p y hd hh]
  apply read_lab p y hd hh d2 d3 (fun z => grid 0 z y) 0 rfl (dz 0 y) (fun _ => yLab p 0 y)
  · exact Eventually.of_forall fun z => y_rate p 0 z y (analytic_z p y z hd hh)
  exact fun i => hasDerivAt_const _ _

def zLab (p : ChartParameters) (z : ℝ) : Laboratory :=
  ![Real.sinh p.η*p.b, -Real.sin (bWidth p.b p.η*z)*bWidth p.b p.η,
    Real.cos (bWidth p.b p.η*z)*bWidth p.b p.η,0,0]

theorem z_rate (p : ChartParameters) (y z : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    labRate p d2 (grid 0 z y) = zLab p z := by
  funext i
  have D := ((analytic_z p y z hd hh).lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    z (dz z y) rfl
  have e (t : ℝ) : gridPhase p 0 t = bWidth p.b p.η*t := by
    simp [gridPhase,bWidth]
    ring
  simp only [Function.comp_def,grid_lab,e,F_zero,mul_zero,sub_zero] at D
  apply D.unique
  have da := (hasDerivAt_id' z).const_mul (bWidth p.b p.η)
  fin_cases i
  · simpa [zLab] using ((hasDerivAt_id' z).const_mul p.b).const_mul (Real.sinh p.η)
  · simpa [zLab] using da.cos
  · simpa [zLab] using da.sin.const_add 2
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

theorem lab_zz (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d2 d2).1 = ![0,-(bWidth p.b p.η)^2,0,0,0] := by
  apply read_lab p y hd hh d2 d2 (fun z => grid 0 z y) 0 rfl (dz 0 y) (zLab p)
  · exact Eventually.of_forall fun z => z_rate p y z hd hh
  intro i
  have da := (hasDerivAt_id' (0:ℝ)).const_mul (bWidth p.b p.η)
  fin_cases i
  · exact hasDerivAt_const _ _
  · simpa [zLab,pow_two] using da.sin.neg.mul_const (bWidth p.b p.η)
  · simpa [zLab] using da.cos.mul_const (bWidth p.b p.η)
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

theorem lab_xz (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d1 d2).1 = ![0,-(xWidth p.a p.η*bWidth p.b p.η),0,0,0] := by
  have e := wz p y hd hh
  rw [form_w] at e
  have E := congrArg Prod.fst (sub_eq_iff_eq_add.mp e)
  simp only [Prod.fst_add,Prod.smul_fst,lab_zz p y hd hh] at E
  rw [E]
  funext i
  fin_cases i <;> simp [temporalQuietWidth,arcRate,longRate,xWidth,bWidth]
  ring


def F1 (p : ChartParameters) (x : ℝ) : ℝ := (f₁ p.S0 p.d x+Z₁ p.S0 p.d x)/Real.sqrt 2
def xPhase (p : ChartParameters) (x : ℝ) : ℝ := Real.cosh p.η * (-p.a*F p x)
def xPhase1 (p : ChartParameters) (x : ℝ) : ℝ := Real.cosh p.η * (-p.a*F1 p x)

def xLab (p : ChartParameters) (y x : ℝ) : Laboratory :=
  ![Real.sinh p.η * (-p.a*F1 p x), -Real.sin (xPhase p x)*xPhase1 p x,
    Real.cos (xPhase p x)*xPhase1 p x, B₁ p.S0 p.d x * Real.cos y, B₁ p.S0 p.d x * Real.sin y]

theorem x_rate (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    ∀ᶠ x in 𝓝 (0:ℝ), labRate p d1 (grid x 0 y) = xLab p y x := by
  obtain ⟨R,hR,h⟩ := meridian_tube_exists p.S0 p.d hh
  have hN : Set.Ioo (-R) R ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hR) hR
  filter_upwards [hN,grid_nhd p y hd hh] with x hx hF
  have hz := Z_hasDeriv p.S0 p.d R x hx hR (fun u hu => (h u hu).1)
  have hf := f_hasDeriv p.S0 p.d x (h x hx).1 hd
  have dF : HasDerivAt (F p) (F1 p x) x := (hf.fun_add hz).div_const _
  have dB := B_hasDeriv p.S0 p.d x (h x hx).1
  have da : HasDerivAt (xPhase p) (xPhase1 p x) x :=
    (dF.const_mul (-p.a)).const_mul (Real.cosh p.η)
  funext i
  have D := (hF.lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq x (dx x y) rfl
  have e (t : ℝ) : gridPhase p t 0 = xPhase p t := by simp [gridPhase,xPhase]
  simp only [Function.comp_def,grid_lab,e,mul_zero,zero_sub,← neg_mul] at D
  apply D.unique
  fin_cases i
  · exact (dF.const_mul (-p.a)).const_mul (Real.sinh p.η)
  · simpa [xLab] using da.cos
  · simpa [xLab] using da.sin.const_add 2
  · exact dB.mul_const _
  · exact dB.mul_const _

theorem lab_xx (p : ChartParameters) (y : ℝ) (hd : p.d ≠ 0) (hh : 0 < p.S0^2-p.d^2) :
    (form p y d1 d1).1 =
      ![Real.sinh p.η * (-p.a*F2 p), -(xWidth p.a p.η)^2,Real.cosh p.η * (-p.a*F2 p),
        -1/(2*B p.S0 p.d 0)*Real.cos y,-1/(2*B p.S0 p.d 0)*Real.sin y] := by
  apply read_lab p y hd hh d1 d1 (fun x => grid x 0 y) 0 rfl (dx 0 y)
    (xLab p y) _ (x_rate p y hd hh)
  intro i
  have hS : p.S0 ≠ 0 := by
    intro he
    rw [he] at hh
    nlinarith [sq_nonneg p.d]
  have dB := actual_B₁_slope p.S0 p.d hS hh
  have df := actual_f₁_slope p.S0 p.d hS hd hh
  have dz₁ := actual_Z₁_slope p.S0 p.d hS hd hh
  have dF : HasDerivAt (F1 p) (F2 p) 0 := by
    unfold F1 F2
    simpa only [add_zero] using (df.fun_add dz₁).div_const (Real.sqrt 2)
  have dA₁ : HasDerivAt (xPhase1 p) (Real.cosh p.η * (-p.a * F2 p)) 0 :=
    (dF.const_mul (-p.a)).const_mul (Real.cosh p.η)
  have dA : HasDerivAt (xPhase p) (xWidth p.a p.η) 0 := by
    have e : xWidth p.a p.η = Real.cosh p.η * (-p.a * meridianFsRate) := by
      unfold xWidth
      ring
    rw [e]
    exact ((source_rates p hd hh).1.const_mul (-p.a)).const_mul (Real.cosh p.η)
  have a0 : xPhase p 0 = 0 := by simp [xPhase]
  have a1 : xPhase1 p 0 = xWidth p.a p.η := by
    unfold xPhase1 F1 xWidth
    rw [(actual_meridian_mix_rates p.S0 p.d).1,mul_comm]
  fin_cases i
  · exact (dF.const_mul (-p.a)).const_mul (Real.sinh p.η)
  · simpa [xLab,a0,a1,pow_two] using dA.sin.neg.fun_mul dA₁
  · simpa [xLab,a0] using dA.cos.fun_mul dA₁
  · exact dB.mul_const _
  · exact dB.mul_const _

#print axioms lab_xx
#print axioms lab_yy
#print axioms lab_zz
#print axioms lab_xz
#print axioms lab_yx
#print axioms lab_yz
end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

