import Dynamics.MovingShearGapChart
import Dynamics.MovingShearBeta

/-! §30.3: realize equal dressed weights from the actual first-order
column, then derive the finite moving gap without replacing the body. -/
namespace SAQG.Full.Dynamics.MovingShearSpecimen
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LoadedBranches
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.MovingShearBeta SAQG.Release.MeasuredFirstBranch
open Set Filter Matrix
open scoped Matrix BigOperators Topology
noncomputable section
set_option maxHeartbeats 1100000

def specimenMass (m Δ : ℝ) (i : Fin 2) : ℝ := if i=0 then m else Real.sqrt (m^2+Δ)
def firstOrderWeight (m Δ p : ℝ) : ℝ := p^2+2*p*(1-p)*m/(m+Real.sqrt (m^2+Δ))

theorem actual_firstOrderSpecimen_exists (m Δ : ℝ) (hm : 0<m) (hΔ : 0<Δ)
    (w : ℝ) (hw : w ∈ Ioo (0:ℝ) 1) :
    ∃ S : SpectralPort (Fin 2), (∀ i, S.mass i = specimenMass m Δ i) ∧
      S.w 0=w ∧ S.w 1=1-w ∧
      (∀ i, 0<S.w i) ∧ Function.Injective (baseGap S) := by
  have hp : ∀ i : Fin 2, 0 < specimenMass m Δ i := by
    intro i; fin_cases i <;> simp [specimenMass,hm,Real.sqrt_pos.2 (by positivity : 0<m^2+Δ)]
  have hCont : Continuous (firstOrderWeight m Δ) := by unfold firstOrderWeight; fun_prop
  have hp0 : firstOrderWeight m Δ 0=0 := by simp [firstOrderWeight]
  have hp1 : firstOrderWeight m Δ 1=1 := by simp [firstOrderWeight]
  have hV : w ∈ firstOrderWeight m Δ '' Icc (0:ℝ) 1 := by
    apply intermediate_value_Icc zero_le_one hCont.continuousOn
    rw [hp0,hp1]
    exact Ioo_subset_Icc_self hw
  obtain ⟨p,hpI,hpW⟩ := hV
  let S : SpectralPort (Fin 2) :=
    ⟨specimenMass m Δ, (fun i => Real.sqrt (if i=0 then p else 1-p)), hp, by
      rw [Fin.sum_univ_two]
      simp [Real.sq_sqrt hpI.1, Real.sq_sqrt (sub_nonneg.mpr hpI.2)]⟩
  have hW0 : S.w 0 = w := by
    rw [← hpW]
    unfold SpectralPort.w
    rw [Fin.sum_univ_two]
    simp [S,SpectralPort.p,specimenMass,firstOrderWeight, Real.sq_sqrt hpI.1,
      Real.sq_sqrt (sub_nonneg.mpr hpI.2)]
    have hn : 0 < m+Real.sqrt (m^2+Δ) := add_pos_of_pos_of_nonneg hm (Real.sqrt_nonneg _)
    field_simp [hm.ne',hn.ne']
    ring
  have hW1 : S.w 1 = 1-w := by
    have h := S.w_unit
    rw [Fin.sum_univ_two,hW0] at h
    linarith
  refine ⟨S,fun _ => rfl,hW0,hW1,?_,?_⟩
  · intro i; fin_cases i
    · simpa [hW0] using hw.1
    · have : 0<1-w := sub_pos.mpr hw.2
      simpa [hW1] using this
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · change m^2=(Real.sqrt (m^2+Δ))^2 at hij
      rw [Real.sq_sqrt (by positivity)] at hij
      linarith
    · change (Real.sqrt (m^2+Δ))^2=m^2 at hij
      rw [Real.sq_sqrt (by positivity)] at hij
      linarith
    · rfl

def actualSpecimenFirstTwo (S : SpectralPort (Fin 2)) (m Δ : ℝ) (hΔ : 0<Δ)
    (hS : ∀ i, S.mass i=specimenMass m Δ i) : BaseFirstTwo S where
  first := 0
  second := 1
  different := by decide
  strictly_first := by
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · unfold baseGap
      rw [hS,hS]
      simp [specimenMass,Real.sq_sqrt (by positivity : 0≤m^2+Δ),hΔ]
  second_le := by
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · rfl

private theorem two_base_gap (S : SpectralPort (Fin 2)) (m Δ : ℝ) (hΔ : 0<Δ)
    (hS : ∀ i, S.mass i=specimenMass m Δ i) :
    baseGap S 0=m^2 ∧ baseGap S 1=m^2+Δ := by
  unfold baseGap
  rw [hS 0,hS 1]
  simp [specimenMass,Real.sq_sqrt (by positivity : 0≤m^2+Δ)]

/-- The actual lower branch of the stated unequal-mass body, including
the end at zero and its physical threshold at load 3Δ/4. -/
theorem original_specimen_lowest_eigenvalue (S : SpectralPort (Fin 2))
    (m Δ c : ℝ) (hΔ : 0<Δ) (hc : 0≤c)
    (hS : ∀ i, S.mass i=specimenMass m Δ i)
    (hw0 : S.w 0=1/2) (hw1 : S.w 1=1/2)
    (hd : Function.Injective (baseGap S)) :
    lowest S c-m^2=(Δ+c-Real.sqrt (Δ^2+c^2))/2 ∧
    c*(Δ-2*(lowest S c-m^2)) =
      2*(lowest S c-m^2)*(Δ-(lowest S c-m^2)) := by
  let B := actualSpecimenFirstTwo S m Δ hΔ hS
  obtain ⟨h₀,h₁⟩ := two_base_gap S m Δ hΔ hS
  have hw : ∀ i, 0<S.w i := by
    intro i; fin_cases i
    · change 0<S.w 0; rw [hw0]; norm_num
    · change 0<S.w 1; rw [hw1]; norm_num
  rcases hc.eq_or_lt with hz|hc'
  · subst c
    have ha := zero_load_first S B
    change lowest S 0=baseGap S 0 at ha
    rw [ha,h₀]
    simp [Real.sqrt_sq_eq_abs,abs_of_pos hΔ]
  let h := lowest S c-m^2
  have hh : 0 < h := by
    have H := (lowest_in_first_gap S B c hc' hw hd).1
    change baseGap S 0 < lowest S c at H
    rw [h₀] at H; exact sub_pos.mpr H
  have hH : h < Δ := by
    have H := (lowest_in_first_gap S B c hc' hw hd).2
    change lowest S c < baseGap S 1 at H
    rw [h₁] at H
    unfold h; linarith
  have hD : 0 < Δ-h := sub_pos.mpr hH
  have hSec := loaded_secular_equation S c hc' hw hd (firstIndex S c hc'.le)
  rw [← lowest_eq S c hc'.le] at hSec
  unfold secular at hSec
  rw [Fin.sum_univ_two,hw0,hw1,h₀,h₁] at hSec
  have hSec' : (1/2:ℝ)/(-h)+(1/2:ℝ)/(Δ-h) = -c⁻¹ := by
    convert hSec using 2 <;> unfold h <;> ring
  have hPoly : c*(Δ-2*h)=2*h*(Δ-h) := by
    field_simp [hh.ne',hD.ne',hc'.ne'] at hSec'
    linear_combination -hSec'
  have h2 : 0 < Δ-2*h :=
    pos_of_mul_pos_right (hPoly ▸ mul_pos (mul_pos (by norm_num) hh) hD) hc'.le
  have hRoot : Δ+c-2*h=Real.sqrt (Δ^2+c^2) := by
    have hnn : 0≤Δ+c-2*h := by linarith
    apply (sq_eq_sq₀ hnn (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    linear_combination 2*hPoly
  exact ⟨by linarith,hPoly⟩

theorem original_specimen_compliance_closed (S : SpectralPort (Fin 2))
    (m Δ : ℝ) (hm : 0<m) (hΔ : 0<Δ) (hWidth : Δ<2*m^2)
    (hS : ∀ i, S.mass i=specimenMass m Δ i) (hw0 : S.w 0=1/2) (hw1 : S.w 1=1/2) :
    (S.T 0)⁻¹=m^2+m^2*Δ/(2*m^2+Δ) ∧ 4*m^2+Δ<4*((S.T 0)⁻¹) := by
  obtain ⟨h₀,h₁⟩ := two_base_gap S m Δ hΔ hS
  have hm2 : 0 < m^2 := by positivity
  have hmD : 0 < m^2+Δ := by positivity
  have H : S.T 0 = (1/2:ℝ)/m^2+(1/2:ℝ)/(m^2+Δ) := by
    rw [S.exact_positive_decomposition 0 le_rfl,Fin.sum_univ_two,zero_add,zero_add,hw0,hw1]
    simpa only [baseGap] using congrArg₂ (fun y z : ℝ => (1/2:ℝ)/y+(1/2:ℝ)/z) h₀ h₁
  have hp : 0 < 2*m^2+Δ := by positivity
  have hv : (S.T 0)⁻¹=m^2+m^2*Δ/(2*m^2+Δ) := by
    rw [H,div_add_div _ _ hm2.ne' hmD.ne', inv_div]
    have ha : (1/2:ℝ)*(m^2+Δ)+m^2*(1/2:ℝ)=(2*m^2+Δ)/2 := by ring
    rw [ha]; field_simp [hp.ne']; ring
  refine ⟨hv,?_⟩
  rw [hv]
  have hh : Δ*(2*m^2+Δ) < 4*m^2*Δ := by nlinarith [mul_pos hΔ (sub_pos.mpr hWidth)]
  have H' : Δ<4*m^2*Δ/(2*m^2+Δ) := (lt_div_iff₀ hp).2 hh
  convert add_lt_add_left H' (4*m^2) using 1 <;> ring

#print axioms actual_firstOrderSpecimen_exists
#print axioms original_specimen_lowest_eigenvalue
#print axioms original_specimen_compliance_closed
end
end SAQG.Full.Dynamics.MovingShearSpecimen
