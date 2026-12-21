import Dynamics.Section31AbelPulse
import Dynamics.Section31MatterCurvature
import Dynamics.Section31ActualFirstWindow

/-! Original concrete §31 prediction. Equal *dressed* weights are not
silently replaced by equal bare column norms: the physical port is
constructed with its actual dress-and-then-load recipe. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open Set Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 900000

private def rawTwoLevel (m Δ p : ℝ) (M : 0<m) (D : 0<Δ) (P : p∈Icc (0:ℝ) 1) :
    SpectralPort (Fin 2) where
  mass := fun i=>Real.sqrt (if i=0 then m else m+Δ)
  column := fun i=>Real.sqrt (if i=0 then p else 1-p)
  positive := by intro i; fin_cases i <;> simp [Real.sqrt_pos.2,M,add_pos M D]
  unit := by
    rw [Fin.sum_univ_two]
    simp [Real.sq_sqrt P.1,Real.sq_sqrt (sub_nonneg.2 P.2)]

/-- Realize the two specified squared masses and two equal dressed
weights using the original physical normalization of the loaded port. -/
theorem actual_two_level_equal_dressed_weights (m Δ : ℝ) (M : 0<m) (D : 0<Δ) :
    ∃ S : SpectralPort (Fin 2),
      baseGap S 0=m ∧ baseGap S 1=m+Δ ∧ (∀ i,S.w i=1/2) := by
  let a := Real.sqrt m
  let b := Real.sqrt (m+Δ)
  let F := fun p : ℝ=>2*p*(p/2+(1-p)*a/(a+b))
  have C : Continuous F := by unfold F; fun_prop
  have Z : F 0=0 := by simp [F]
  have O : F 1=1 := by norm_num [F]
  obtain ⟨p,P,Q⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) C.continuousOn
    (show (1/2:ℝ)∈Icc (F 0) (F 1) by rw [Z,O]; norm_num)
  let S := rawTwoLevel m Δ p M D P
  have W₀ : S.w 0=1/2 := by
    rw [←Q,SpectralPort.w,Fin.sum_univ_two]
    have A₀ : a≠0 := (Real.sqrt_pos.2 M).ne'
    simp only [S,rawTwoLevel,SpectralPort.p,Fin.isValue]
    change 2*(Real.sqrt p)^2*((Real.sqrt p)^2*a/(a+a) +
      (Real.sqrt (1-p))^2*a/(a+b))=_
    rw [Real.sq_sqrt P.1,Real.sq_sqrt (sub_nonneg.2 P.2)]
    unfold F
    field_simp [A₀,(add_pos (Real.sqrt_pos.2 M) (Real.sqrt_pos.2 (add_pos M D))).ne']
    ring
  have W₁ : S.w 1=1/2 := by
    have U := S.w_unit
    rw [Fin.sum_univ_two,W₀] at U
    linarith
  refine ⟨S,?_,?_,fun i=>?_⟩
  · exact Real.sq_sqrt M.le
  · exact Real.sq_sqrt (add_pos M D).le
  · fin_cases i
    · exact W₀
    · exact W₁

def twoBaseFirst (S : SpectralPort (Fin 2)) (m Δ : ℝ) (D : 0<Δ)
    (L : baseGap S 0=m) (U : baseGap S 1=m+Δ) : BaseFirstTwo S where
  first := 0
  second := 1
  different := by decide
  strictly_first := by
    intro i I
    fin_cases i
    · exact (I rfl).elim
    · change baseGap S 0<baseGap S 1
      rw [L,U]; linarith
  second_le := by
    intro i I
    fin_cases i
    · exact (I rfl).elim
    · exact le_rfl

theorem physical_two_distinct_visible_base (S : SpectralPort (Fin 2)) (m Δ : ℝ)
    (D : 0<Δ) (L : baseGap S 0=m) (U : baseGap S 1=m+Δ) :
    Function.Injective (baseGap S) := by
  intro i j H
  fin_cases i <;> fin_cases j
  · rfl
  · have E : baseGap S 0=baseGap S 1 := H
    rw [L,U] at E
    exfalso
    linarith
  · have E : baseGap S 1=baseGap S 0 := H
    rw [L,U] at E
    exfalso
    linarith
  · rfl

private theorem two_level_chart_formulas (S : SpectralPort (Fin 2)) (m Δ t : ℝ)
    (D : 0<Δ) (_T : 0≤t) (Q : t≤1/4)
    (L : baseGap S 0=m) (U : baseGap S 1=m+Δ) (W : ∀ i,S.w i=1/2) :
    loadChart S 0 (m+Δ*t) = 2*Δ*t*(1-t)/(1-2*t) ∧
    chartSlope S 0 (m+Δ*t) = 2*(1-2*t+2*t^2)/(1-2*t)^2 := by
  have J : (Finset.univ : Finset (Fin 2)).erase 0={1} := by decide
  have K : 0<1-t := by linarith
  have V : 0<1-2*t := by linarith
  have DD : 0<Δ-Δ*t := by nlinarith only [mul_pos D K]
  have E : chartDen S 0 (m+Δ*t)=(1-2*t)/(2*(1-t)) := by
    unfold chartDen regularSum
    simp only [J,Finset.sum_singleton,L,U,W]
    field_simp [D.ne',K.ne',DD.ne']
    ring
  constructor
  · unfold loadChart
    rw [E,L]
    field_simp [V.ne',K.ne']
    ring
  · unfold chartSlope regularSlope
    simp only [E,J,Finset.sum_singleton,L,U,W]
    field_simp [D.ne',V.ne',K.ne',DD.ne']
    ring

/-- Pointwise binding of the exact rational response in three:pulse-example
to the same true chart throughout the entire sampled matter range. -/
theorem physical_two_level_first_pulse_ratio (S : SpectralPort (Fin 2)) (m Δ : ℝ)
    (D : 0<Δ) (L : baseGap S 0=m) (U : baseGap S 1=m+Δ) (W : ∀ i,S.w i=1/2) :
    let B := twoBaseFirst S m Δ D L U
    lowest S 0=m ∧ m+Δ/4<lowest S Δ ∧ actualMatterSlope S B 0=1/2 ∧
    ∀ u∈Icc (0:ℝ) 1, ∃ c∈Icc (0:ℝ) Δ,
      lowest S c=m+Δ*(u/4) ∧
      actualMatterSlope S B c/actualMatterSlope S B 0=twoLevelPulseResponse u := by
  intro B
  have V (i : Fin 2) : 0<S.w i := by rw [W]; norm_num
  have I := physical_two_distinct_visible_base S m Δ D L U
  have m0 : lowest S 0=m := (zero_load_first S B).trans L
  have Mid : m+Δ/4<lowest S Δ := by
    by_contra! H
    let t := (lowest S Δ-m)/Δ
    have N : 0≤t := div_nonneg (sub_nonneg.2 (m0 ▸
      lowest_monotone S (show (0:ℝ)≤0 from le_rfl) D.le)) D.le
    have O : t≤1/4 := (div_le_iff₀ D).2 (by linarith)
    have Eq : lowest S Δ=m+Δ*t := by unfold t; field_simp [D.ne']; ring
    have X := chart_inverts_actual S B Δ D.le V I
    change loadChart S 0 (lowest S Δ)=Δ at X
    rw [Eq,(two_level_chart_formulas S m Δ t D N O L U W).1] at X
    have Q : 0<1-2*t := by linarith
    have T : 2*Δ*t*(1-t) ≤ (3*Δ/4)*(1-2*t) := by
      have TT : 0≤Δ*(1-4*t)*(3-2*t)/4 :=
        div_nonneg (mul_nonneg (mul_nonneg D.le (by linarith)) (by linarith)) (by norm_num)
      nlinarith only [TT]
    have Z : Δ≤3*Δ/4 := calc
      Δ = _ := X.symm
      _ ≤ _ := (div_le_iff₀ Q).2 T
    linarith
  have r0 : actualMatterSlope S B 0=1/2 := by
    change (chartSlope S 0 (lowest S 0))⁻¹=1/2
    rw [m0,show m=m+Δ*0 by ring,(two_level_chart_formulas S m Δ 0 D le_rfl (by norm_num) L U W).2]
    norm_num
  refine ⟨m0,Mid,r0,?_⟩
  intro u U₀
  have T : 0≤u/4 := by linarith [U₀.1]
  have Q : u/4≤1/4 := by linarith [U₀.2]
  have C : ContinuousOn (lowest S) (Icc (0:ℝ) Δ) :=
    (lowest_lip_domain S).continuousOn.mono fun _ U=>U.1
  have HI : m+Δ*(u/4) ∈ Icc (lowest S 0) (lowest S Δ) := by
    rw [m0]
    exact ⟨by linarith [mul_nonneg D.le T],
      (show m+Δ*(u/4)≤m+Δ/4 by nlinarith [mul_le_mul_of_nonneg_left Q D.le]).trans Mid.le⟩
  obtain ⟨c,CT,E⟩ := intermediate_value_Icc D.le C HI
  refine ⟨c,CT,E,?_⟩
  rw [r0]
  change (chartSlope S 0 (lowest S c))⁻¹/(1/2)=twoLevelPulseResponse u
  rw [E,(two_level_chart_formulas S m Δ (u/4) D T Q L U W).2]
  unfold twoLevelPulseResponse
  have V₀ : 1-2*(u/4)≠0 := (show 0<1-2*(u/4) by linarith).ne'
  have Z₀ : 1-2*(u/4)+2*(u/4)^2≠0 :=
    (show 0<1-2*(u/4)+2*(u/4)^2 by nlinarith [sq_nonneg (u/4)]).ne'
  field_simp [V₀,Z₀]

#print axioms actual_two_level_equal_dressed_weights
#print axioms physical_two_distinct_visible_base
#print axioms physical_two_level_first_pulse_ratio

end
end SAQG.Full.Dynamics.Section31
