import Dynamics.Section31ActualTwoLevel
import Dynamics.Section31ActualSpectralSum
import Dynamics.Section31PhysicalAbelCoordinate
import Dynamics.LoadedBranchChart

/-! Original §31 numerical-free two-level witness. All rates are
evaluated at the bare endpoint of the physical added-load half-line,
so the first and second calibrated load coefficients are right rates. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LoadedBranches
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LoadedBranchChart
open SAQG.Release.MeasuredFirstBranch
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_two_level_entire_probe_window (S : SpectralPort (Fin 2))
    (m Δ : ℝ) (M : 0<m) (D : 0<Δ) (DM : Δ<2*m)
    (L : baseGap S 0=m) (U : baseGap S 1=m+Δ) (W : ∀ i,S.w i=1/2) :
    let B := twoBaseFirst S m Δ D L U
    4*m+Δ∈Ioo (4*lowest S 0) (firstWindowUpper S B 0 Δ Δ le_rfl) := by
  intro B
  obtain ⟨F,C,_,_⟩ := physical_two_level_first_pulse_ratio S m Δ D L U W
  have I := physical_two_distinct_visible_base S m Δ D L U
  let P := loadedPort S 0 le_rfl
  let k := firstIndex S 0 le_rfl
  let j := secondIndex S B 0 le_rfl
  have K : k=(zeroLabels S I) 0 := by
    have J : P.mass k=P.mass ((zeroLabels S I) 0) := by
      rw [←lowest_eq S 0 le_rfl,F,labelled_zero_mass S I 0,L]
    exact Section16PoleOnset.loaded_mass_injective_on_halfline S 0 le_rfl (fun i=>by rw [W]; norm_num) I J
  have J : j=(zeroLabels S I) 1 := by
    obtain ⟨i,Hi⟩ := (zeroLabels S I).surjective j
    fin_cases i
    · exact False.elim ((secondIndex_spec S B 0 le_rfl).1 (Hi.symm.trans K.symm))
    · exact Hi.symm
  have X : m+Δ=P.mass j := by rw [J,labelled_zero_mass S I 1,U]
  have V : m<Real.sqrt m*Real.sqrt (m+Δ) := by
    have T := Real.sqrt_lt_sqrt M.le (lt_add_of_pos_right m D)
    simpa only [Real.mul_self_sqrt M.le] using mul_lt_mul_of_pos_left T (Real.sqrt_pos.2 M)
  have Upper₂ : 4*m+Δ<(Real.sqrt (lowest S 0)+Real.sqrt (P.mass j))^2 := by
    rw [F,←X]
    nlinarith only [V,Real.sq_sqrt M.le,Real.sq_sqrt (add_pos M D).le]
  have T : S.T 0=(1/2:ℝ)/m+(1/2:ℝ)/(m+Δ) := by
    rw [S.exact_positive_decomposition 0 le_rfl,Fin.sum_univ_two,W 0,W 1,zero_add,zero_add]
    exact congrArg₂ (·+·) (congrArg (fun y=>(1/2:ℝ)/y) L) (congrArg (fun y=>(1/2:ℝ)/y) U)
  have E : (S.T 0)⁻¹=2*m*(m+Δ)/(2*m+Δ) := by
    rw [T]
    have J : (1/2:ℝ)/m+(1/2:ℝ)/(m+Δ)≠0 := by positivity
    have E : (2*m*(m+Δ)/(2*m+Δ))*((1/2:ℝ)/m+(1/2:ℝ)/(m+Δ))=1 := by
      field_simp [M.ne',(add_pos M D).ne',(show 0<2*m+Δ by positivity).ne']
      ring
    calc
      _ = 1*((1/2:ℝ)/m+(1/2:ℝ)/(m+Δ))⁻¹ := (one_mul _).symm
      _ = (2*m*(m+Δ)/(2*m+Δ)*((1/2:ℝ)/m+(1/2:ℝ)/(m+Δ)))*
          ((1/2:ℝ)/m+(1/2:ℝ)/(m+Δ))⁻¹ :=
        congrArg (fun r : ℝ=>r*((1/2:ℝ)/m+(1/2:ℝ)/(m+Δ))⁻¹) E.symm
      _ = _ := by rw [mul_assoc,mul_inv_cancel₀ J,mul_one]
  have Upper₃ : 4*m+Δ<4*((S.T 0)⁻¹+0) := by
    rw [E,add_zero,←mul_div_assoc,lt_div_iff₀ (show 0<2*m+Δ by positivity)];
      nlinarith only [mul_pos D (sub_pos.2 DM)]
  refine ⟨by rw [F]; linarith,?_⟩
  unfold firstWindowUpper
  rw [min_self,zero_add]
  exact lt_min (lt_min (by linarith) Upper₂) Upper₃

theorem actual_two_level_right_curvature_value (S : SpectralPort (Fin 2))
    (m Δ : ℝ) (D : 0<Δ) (L : baseGap S 0=m) (U : baseGap S 1=m+Δ)
    (W : ∀ i,S.w i=1/2) :
    let B := twoBaseFirst S m Δ D L U
    actualMatterSlope S B 0=1/2 ∧
      measuredCurvatureSum S 0 le_rfl= -1/(2*Δ) ∧
      HasDerivWithinAt (actualMatterSlope S B) (-1/(2*Δ)) (Ici 0) 0 := by
  intro B
  have I := physical_two_distinct_visible_base S m Δ D L U
  have V (i : Fin 2) : 0<S.w i := by rw [W]; norm_num
  obtain ⟨X,_,R,_⟩ := physical_two_level_first_pulse_ratio S m Δ D L U W
  let P := loadedPort S 0 le_rfl
  let k := firstIndex S 0 le_rfl
  have K : (zeroLabels S I) 0=k := by
    apply Section16PoleOnset.loaded_mass_injective_on_halfline S 0 le_rfl V I
    rw [labelled_zero_mass S I 0,L,←lowest_eq S 0 le_rfl,X]
  have N : (Finset.univ : Finset (Fin 2)).erase k = {(zeroLabels S I) 1} := by
    ext i
    obtain ⟨j,rfl⟩ := (zeroLabels S I).surjective i
    rw [←K]
    fin_cases j <;> simp
  have PZ (i : Fin 2) : P.p (zeroLabels S I i)=S.w i := by
    have H := projector_zero S V I i
    rw [projector_eq S V I i le_rfl,physicalLabels,dite_eq_right (lt_irrefl _)] at H
    exact H
  have Eq : measuredCurvatureSum S 0 le_rfl= -1/(2*Δ) := by
    unfold measuredCurvatureSum
    change -2*P.p k*(∑ i∈Finset.univ.erase k,P.p i/(P.mass i-P.mass k))=_
    rw [N,Finset.sum_singleton,←K,labelled_zero_mass S I 0,labelled_zero_mass S I 1,
      PZ 0,PZ 1,L,U,W 0,W 1]
    field_simp [D.ne']; ring
  exact ⟨R,Eq,Eq ▸ (actual_matter_spectral_sum_right S B 0 le_rfl V I).1⟩

theorem actual_two_level_exact_normalized_pulse (S : SpectralPort (Fin 2))
    (m Δ : ℝ) (D : 0<Δ) (L : baseGap S 0=m) (U : baseGap S 1=m+Δ)
    (W : ∀ i,S.w i=1/2) :
    let B := twoBaseFirst S m Δ D L U
    let P := pulseAverage (fun u=>physicalCutProjector S B (m+Δ*(u/4))/actualMatterSlope S B 0)
    3/5<P ∧ P<2/3 := by
  intro B P
  have F := (physical_two_level_first_pulse_ratio S m Δ D L U W).2.2.2
  have E : P=pulseAverage twoLevelPulseResponse := by
    unfold P pulseAverage
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u U
    obtain ⟨c,_,H,J⟩ := F u (Ioo_subset_Icc_self U)
    change _ * (physicalCutProjector S B (m+Δ*(u/4))/actualMatterSlope S B 0) = _
    rw [←H]
    exact congrArg (fun z=>_ * z) J
  rw [E]
  exact equal_two_level_pulse_exact_bracket

theorem actual_two_level_exact_normalized_curvature (S : SpectralPort (Fin 2))
    (m Δ : ℝ) (D : 0<Δ) (L : baseGap S 0=m) (U : baseGap S 1=m+Δ)
    (W : ∀ i,S.w i=1/2) :
    let B := twoBaseFirst S m Δ D L U
    let r := actualMatterSlope S B 0
    let k := measuredCurvatureSum S 0 le_rfl
    (0:ℝ)=0 ∧ (1:ℝ)=1 ∧ 1-((4*m+Δ)-4*lowest S 0)*k/(2*r^2)=2 := by
  intro B r k
  obtain ⟨R,K,_⟩ := actual_two_level_right_curvature_value S m Δ D L U W
  have E := (physical_two_level_first_pulse_ratio S m Δ D L U W).1
  refine ⟨rfl,rfl,?_⟩
  change 1-((4*m+Δ)-4*lowest S 0)*measuredCurvatureSum S 0 le_rfl/
    (2*(actualMatterSlope S B 0)^2)=2
  rw [E,R,K]
  field_simp [D.ne']; ring

#print axioms actual_two_level_entire_probe_window
#print axioms actual_two_level_right_curvature_value
#print axioms actual_two_level_exact_normalized_pulse
#print axioms actual_two_level_exact_normalized_curvature
end
end SAQG.Full.Dynamics.Section31
