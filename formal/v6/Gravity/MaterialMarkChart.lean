import Gravity.MaterialMarkRemainder

/-! Instantiation of the actual angular mark's analytic local chart.
The generic principal registration split was proved separately. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.QuietMaterialReference

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

private theorem x_coord (q : MovingInput) : AnalyticAt ℝ cx q :=
  analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
private theorem z_coord (q : MovingInput) : AnalyticAt ℝ cz q :=
  analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
private theorem y_coord (q : MovingInput) : AnalyticAt ℝ cy q :=
  analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
private theorem scalar_offset (q : MovingInput) (i : Fin 13) :
    AnalyticAt ℝ (fun r : MovingInput => r.2 i) q :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) i).analyticAt _).comp analyticAt_snd

private theorem actual_radius_analytic (p : ChartParameters) (q : MovingInput)
    (hB : 0<S p.S0 (cx q)^2-p.d^2) : AnalyticAt ℝ (movingRadius p) q := by
  unfold movingRadius
  exact ((real_meridian_B_analytic p.S0 p.d (cx q) hB).comp (x_coord q)).add (scalar_offset q 3)

private theorem actual_azimuth_analytic (q : MovingInput) : AnalyticAt ℝ movingAzimuth q := by
  unfold movingAzimuth
  exact (y_coord q).add (scalar_offset q 4)

private theorem actual_U_analytic (p : ChartParameters) (q : MovingInput) (r₀ : ℝ)
    (hr₀ : 0<r₀) (hd : p.d≠0)
    (hTube : ∀ u∈Ioo (-r₀) r₀,
      0<S p.S0 u^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hq : cx q∈Ioo (-r₀) r₀) :
    AnalyticAt ℝ (movingU p) q := by
  have H : AnalyticAt ℝ (fun v : LaboratoryCompact => v.2.2.2.2.2) (movingActualField p q) :=
    analyticAt_snd.comp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))
  unfold movingU
  exact H.comp (moving_actual_field_analytic p r₀ hr₀ hd hTube q hq)

private theorem actual_Inv_analytic (p : ChartParameters) (q : MovingInput) (r₀ : ℝ)
    (hr₀ : 0<r₀) (hd : p.d≠0)
    (hTube : ∀ u∈Ioo (-r₀) r₀,
      0<S p.S0 u^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hq : cx q∈Ioo (-r₀) r₀) :
    AnalyticAt ℝ (movingInv p) q := by
  have hB₀ := real_meridian_B_analytic p.S0 p.d (cx q) (hTube _ hq).1
  have hFb : AnalyticAt ℝ (fun u => f p.S0 p.d (cx u)) q := by
    exact (((hB₀.pow 2).sub analyticAt_const).div_const).comp (x_coord q)
  have hZb : AnalyticAt ℝ (fun u => Z p.S0 p.d (cx u)) q :=
    (real_meridian_Z_analytic_at p.S0 p.d r₀ (cx q) hd hr₀ hq hTube).comp (x_coord q)
  have hfs : AnalyticAt ℝ (fun u => (f p.S0 p.d (cx u)+Z p.S0 p.d (cx u))/Real.sqrt 2) q :=
    (hFb.add hZb).div_const
  have hc : AnalyticAt ℝ (fun u : MovingInput => centralSource p u+u.2 9) q :=
    ((hZb.sub hFb).div_const).add (scalar_offset q 9)
  have hz : AnalyticAt ℝ (fun u : MovingInput => axialSource p u+u.2 10) q :=
    ((z_coord q).add ((analyticAt_const.mul hfs).div_const)).add (scalar_offset q 10)
  have hθ : AnalyticAt ℝ (fun u : MovingInput => p.θ+u.2 11) q :=
    analyticAt_const.add (scalar_offset q 11)
  have hR : AnalyticAt ℝ offOffset q := by
    unfold offOffset
    exact ((((scalar_offset q 5).smul analyticAt_const).add
      ((scalar_offset q 6).smul analyticAt_const)).add
      ((scalar_offset q 7).smul analyticAt_const)).add ((scalar_offset q 8).smul analyticAt_const)
  unfold movingInv
  exact registered_inverse_analytic p.κ p.k (y_coord q) hR hc hz hθ (scalar_offset q 12)

attribute [local irreducible] movingRadius movingAzimuth literalMovingHeight movingU movingInv

theorem actual_moving_mark_analytic (p : ChartParameters) (r₀ : ℝ)
    (hr₀ : 0<r₀) (hd : p.d≠0) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hTube : ∀ u∈Ioo (-r₀) r₀,
      0<S p.S0 u^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (q v : MovingInput) (hq : cx q∈Ioo (-r₀) r₀)
    (hp : 0<normSq p.κ (lieRate (movingU p) (movingInv p) v q)) :
    AnalyticAt ℝ (movingActualMark p) (q,v) := by
  unfold movingActualMark
  apply actual_jet_mark_analytic
  · exact actual_radius_analytic p q (hTube _ hq).1
  · exact actual_azimuth_analytic q
  · exact actual_source_height_analytic p q ha hab (hTube _ hq).1
  · exact actual_U_analytic p q r₀ hr₀ hd hTube hq
  · exact actual_Inv_analytic p q r₀ hr₀ hd hTube hq
  · exact hp

#print axioms actual_moving_mark_analytic

end
end SAQG.Sections.Gravity.MaterialMarkRemainder

