import Gravity.MaterialCKPrincipalLinear
import Gravity.MaterialFourthJetCurlTransport

/-! Original §9 ll.2776–2783. The two temporal controls are applied to
the genuine 13-row principal CK linear operator, with its measured
P,Q and completion rows, not an arbitrary nonsingular table. This
checks the two-control jet at fixed lower data. Constructing the visiting
analytic history and proving its unchanged lower jets is separate. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000
open Matrix Set
open scoped Topology Matrix ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialCurl

def actualFourthJetReadout : RingControls →ₗ[ℝ] (Fin 13→ℝ) where
  toFun v := Fin.addCases (m:=10) (n:=3) 0 ![v 0,0,v 1]
  map_add' a b := by
    funext i
    induction i using Fin.addCases (m:=10) (n:=3) with
    | left i => simp
    | right i =>
      simp only [Pi.add_apply,Fin.addCases_right]
      fin_cases i <;> simp
  map_smul' c a := by
    funext i
    induction i using Fin.addCases (m:=10) (n:=3) with
    | left i => simp
    | right i =>
      simp only [Pi.smul_apply,Fin.addCases_right]
      fin_cases i <;> simp

def actualFourthJetDecoder (p : ChartParameters) (j : LowerCKJet) (N : Tangent) :
    RingControls →ₗ[ℝ] FieldOffsets :=
  ((analyticCKMatrix p j N)⁻¹).mulVecLin.comp actualFourthJetReadout

theorem original_actual_fourth_jet_has_prescribed_readings
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (hA : (analyticCKMatrix p j N).det≠0) (τ : RingControls) :
    actualCKMap p j N (actualFourthJetDecoder p j N τ)=
      Fin.addCases (m:=10) (n:=3) 0 ![τ 0,0,τ 1] := by
  rw [←LinearMap.toMatrix'_mulVec,actual_CK_matrix_represents_readout]
  change (analyticCKMatrix p j N) *ᵥ ((analyticCKMatrix p j N)⁻¹ *ᵥ actualFourthJetReadout τ)=_
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),one_mulVec]
  rfl

theorem original_actual_two_fourth_jet_controls_independent
    (p : ChartParameters) (j : LowerCKJet) (N : Tangent)
    (hA : (analyticCKMatrix p j N).det≠0) :
    Function.Injective (actualFourthJetDecoder p j N) := by
  intro a b e
  have h := congrArg (actualCKMap p j N) e
  rw [original_actual_fourth_jet_has_prescribed_readings p j N hA,
    original_actual_fourth_jet_has_prescribed_readings p j N hA] at h
  funext i
  fin_cases i
  · exact congrFun h (Fin.natAdd 10 (0:Fin 3))
  · exact congrFun h (Fin.natAdd 10 (2:Fin 3))

def sourceFourthJetForcing (g : CKForcing) (τ : RingControls) (t : ℝ) : CKForcing where
  ds_gss := g.ds_gss
  a := g.a
  da := g.da
  dss_g := g.dss_g
  registerP := g.registerP+(t^2/2)*τ 0
  registerPY := g.registerPY
  completion := g.completion+(t^2/2)*τ 1

theorem original_actual_fourth_jet_perturbation_rhs
    (p : ChartParameters) (j : LowerCKJet) (g : CKForcing) (τ : RingControls) (t : ℝ) :
    analyticCKRHS p j (sourceFourthJetForcing g τ t)-analyticCKRHS p j g =
      (t^2/2) • actualFourthJetReadout τ := by
  funext i
  induction i using Fin.addCases (m:=10) (n:=3) with
  | left i =>
    simp only [analyticCKRHS,Pi.sub_apply,Pi.smul_apply,actualFourthJetReadout,
      LinearMap.coe_mk,AddHom.coe_mk,Fin.addCases_left,Pi.zero_apply,smul_eq_mul]
    have e : lowerGramRight p j (sourceFourthJetForcing g τ t)=lowerGramRight p j g := rfl
    rw [e,sub_self,mul_zero]
  | right i =>
    simp only [analyticCKRHS,Pi.sub_apply,Pi.smul_apply,actualFourthJetReadout,
      LinearMap.coe_mk,AddHom.coe_mk,Fin.addCases_right,smul_eq_mul]
    fin_cases i <;> simp [sourceFourthJetForcing]

theorem original_actual_frozen_jet_acceleration_change
    (p : ChartParameters) (j : LowerCKJet) (g : CKForcing) (N : Tangent)
    (τ : RingControls) (t : ℝ) :
    solvedCovariantCK p j (sourceFourthJetForcing g τ t) N-solvedCovariantCK p j g N =
      (t^2/2) • actualFourthJetDecoder p j N τ := by
  rw [solvedCovariantCK,solvedCovariantCK,←mulVec_sub,original_actual_fourth_jet_perturbation_rhs,mulVec_smul]
  rfl

/-- With the physical lower coefficients frozen, differentiating the
actual covariant acceleration change twice gives the exact fourth-jet
coefficient, with value and first derivative zero. -/
theorem original_actual_frozen_fourth_jet_controls
    (p : ChartParameters) (j : LowerCKJet) (g : CKForcing) (N : Tangent) (τ : RingControls) :
    let A := fun t=>solvedCovariantCK p j (sourceFourthJetForcing g τ t) N-
      solvedCovariantCK p j g N
    A 0=0 ∧ HasDerivAt A 0 0 ∧
      HasDerivAt (deriv A) (actualFourthJetDecoder p j N τ) 0 := by
  intro A
  let v := actualFourthJetDecoder p j N τ
  have EQ : A=fun t:ℝ=>(t^2/2) • v :=
    funext fun t=>original_actual_frozen_jet_acceleration_change p j g N τ t
  have h (t : ℝ) : HasDerivAt (fun s:ℝ=>(s^2/2) • v) (t • v) t := by
    have e : HasDerivAt (fun s:ℝ=>s^2/2) t t := by
      have H : HasDerivAt (fun s:ℝ=>s) 1 t := hasDerivAt_id t
      convert (H.mul H).div_const 2 using 1
      · funext x; change x^2/2=x*x/2; rw [pow_two]
      · ring
    exact e.smul_const v
  rw [EQ]
  have E : deriv (fun s:ℝ=>(s^2/2) • v)=fun t:ℝ=>t • v :=
    funext fun t=>(h t).deriv
  rw [E]
  refine ⟨by simp,by simpa using h 0,?_⟩
  simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v)

#print axioms original_actual_fourth_jet_has_prescribed_readings
#print axioms original_actual_two_fourth_jet_controls_independent
#print axioms original_actual_fourth_jet_perturbation_rhs
#print axioms original_actual_frozen_jet_acceleration_change
#print axioms original_actual_frozen_fourth_jet_controls
end SAQG.Sections.Gravity.MaterialGramConnection
