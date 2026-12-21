import Causal.ActualDirectTransfer
import Causal.ActualConsecutiveTransfer
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Actual direct-versus-subdivided transfer at the concrete 1,2,3
registration. We compare in the same source Q coordinates with explicit
measured outer phase alignment. The alternative outward U/V
representatives are related by the displayed source tip displacement;
we do not assume the unreduced five-leg kernels are the same. -/
namespace SAQG.Causal.FacetTransport
open Filter MeasureTheory Complex Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem actual_outer_exit_representatives_differ_by_tip (m x q u v : ℝ) :
    actualNewControlRead (secondChronologicalLinearSlice (secondPhysicalUV (m,q),u))-
      actualNewControlRead (directChronologicalLinearSlice (directPhysicalUV (x,q),v)) =
      tipDifferential 3 ⟨0,0,0,-(3*q)/2⟩ := by
  funext i
  cases i <;>
    norm_num [actualNewControlRead,second_chronological_linear_slice_value,
      direct_chronological_linear_slice_value,secondPhysicalUV,directPhysicalUV,
      secondOldControl,secondNewControl,directOldControl,directNewControl,chronControl,chronControlSlot,
      chronologicalOldPole,chronologicalNewPole,oldLengthSlot,newLengthSlot,northPoleImpulse,
      Pi.single_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Fin.ext_iff,tipDifferential]
  all_goals ring

theorem source_step_interval_is_raw_interval (S : StepGeometry ℝ) :
    S.tau=SAQG.Sixth.CutGluing.rawInterval (16*S.volume*S.sqrtA/(9*S.charge))
      S.a S.equator S.poles S.x S.y := by
  rw [StepGeometry.tau_closed]
  have d := S.charge_pos.ne'
  have x := S.x_pos.ne'
  have y := (S.x_pos.trans S.ordered).ne'
  have l := S.L_pos.ne'
  unfold SAQG.Sixth.CutGluing.rawInterval StepGeometry.D StepGeometry.H StepGeometry.L at *
  field_simp [d,x,y,l]

theorem actual_chronological_subdivision_defect (c : ℝ) (hc : 0<c) :
    (directSourceStep c hc).tau < (secondSourceStep c hc).tau+(sourceReferenceStep c hc).tau := by
  let W := sourceReferenceStep c hc
  let C := 16*W.volume*W.sqrtA/(9*W.charge)
  have hC : 0<C := div_pos (mul_pos (mul_pos (by norm_num) W.volume_pos) W.sqrtA_pos)
    (mul_pos (by norm_num) hc)
  have hp : 0<W.a := pow_pos W.sqrtA_pos _
  have H := SAQG.Sixth.CutGluing.raw_insertion_strict (C:=C) (a:=W.a) (E:=W.equator) (Z:=W.poles)
    (x:=1) (b:=2) (y:=3) hC hp W.equator_pos W.poles_pos (by norm_num) (by norm_num) (by norm_num)
  rw [source_step_interval_is_raw_interval,source_step_interval_is_raw_interval (secondSourceStep c hc),
    source_step_interval_is_raw_interval (sourceReferenceStep c hc)]
  rw [add_comm]
  exact H

private theorem distinct_phase_at_frequency (ħ t u : ℝ) (hh : 0<ħ) (htu : u<t) :
    ∃ k : ℝ, phase ħ t k≠phase ħ u k := by
  let d := t-u
  let r := 2*Real.pi*ħ*d
  let k := √(1/r)
  have hd : 0<d := sub_pos.2 htu
  have hr : 0<r := by unfold r; positivity
  have hk : k^2=1/r := Real.sq_sqrt (div_nonneg (by norm_num) hr.le)
  have E : -d*(2*Real.pi*ħ*k)^2/(2*ħ)=-Real.pi := by
    calc
      _ = (-d*(2*Real.pi*ħ)^2/(2*ħ))*k^2 := by ring
      _ = _ := by
        rw [hk]
        unfold r
        field_simp [hh.ne', Real.pi_ne_zero, hd.ne']
  have Q : phase ħ d k = (-1 : ℂ) := by
    unfold phase
    rw [E,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  have R := phase_add ħ d u k
  have L : d+u=t := by simp [d]
  rw [L,Q] at R
  refine ⟨k,?_⟩
  intro h
  have H : (-1:ℂ)*phase ħ u k=1*phase ħ u k := by rw [← R,h,one_mul]
  have nz : phase ħ u k≠0 := Complex.exp_ne_zero _
  exact (by norm_num : (-1:ℂ)≠1) (mul_right_cancel₀ nz H)

theorem actual_free_intervals_distinguish_mod_scalar (ħ t u : ℝ) (hh : 0<ħ) (htu : u<t) (z : ℂ) :
    ∃ f : Wave, reducedUnitary ħ t f≠z•reducedUnitary ħ u f := by
  have K : ∃ k : ℝ, phase ħ t k≠z*phase ħ u k := by
    by_cases h : z=1
    · simpa only [h,one_mul] using distinct_phase_at_frequency ħ t u hh htu
    · refine ⟨0,?_⟩
      simpa [phase,ne_comm] using h
  obtain ⟨k,hk⟩ := K
  have Ct : Continuous (phase ħ t) := by unfold phase; fun_prop
  have Cu : Continuous (fun p => z*phase ħ u p) := by unfold phase; fun_prop
  have O : IsOpen {p : ℝ | phase ħ t p≠z*phase ħ u p} := (isClosed_eq Ct Cu).isOpen_compl
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.1 O k hk
  let B := Metric.ball k r
  have hb : volume B≠⊤ := by rw [show B=Metric.ball k r from rfl,Real.volume_ball]; exact ENNReal.ofReal_ne_top
  let g : Wave := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hb 1
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  refine ⟨F.symm g,?_⟩
  intro h
  change F.symm (fourierStep ħ t (F (F.symm g))) =
    z•F.symm (fourierStep ħ u (F (F.symm g))) at h
  rw [F.apply_symm_apply,← F.symm.map_smul] at h
  have e := F.symm.injective h
  have e₀ : ∀ᵐ p ∂volume, p∈B → g p=1 :=
    indicatorConstLp_coeFn_mem (p:=2) (hs:=Metric.isOpen_ball.measurableSet) (hμs:=hb) (c:=(1:ℂ))
  have A : ∀ᵐ p ∂volume, p∉B := by
    filter_upwards [fourierStep_ae ħ t g,fourierStep_ae ħ u g,e₀,
      Lp.coeFn_smul z (fourierStep ħ u g)] with p E J H S
    intro hp
    have p₁ : fourierStep ħ t g p=z*fourierStep ħ u g p := by
      rw [e]
      simpa only [Pi.smul_apply,smul_eq_mul] using S
    rw [E,J,H hp,mul_one,mul_one] at p₁
    exact (hrB hp) p₁
  have zz : volume B=0 := by simpa only [not_not,Set.ofPred_mem_eq] using (ae_iff.1 A)
  rw [show B=Metric.ball k r from rfl,Real.volume_ball,ENNReal.ofReal_eq_zero] at zz
  linarith

theorem actual_free_intervals_distinguish_l2_waves (ħ t u : ℝ) (hh : 0<ħ) (htu : u<t) :
    ∃ f : Wave, reducedUnitary ħ t f≠reducedUnitary ħ u f := by
  simpa only [one_smul] using actual_free_intervals_distinguish_mod_scalar ħ t u hh htu 1

theorem direct_and_second_exit_have_same_source_q_tip_shift (m x q u v : ℝ) :
    actualNewControlRead (secondChronologicalLinearSlice (secondPhysicalUV (m,q),u))-
      actualNewControlRead (directChronologicalLinearSlice (directPhysicalUV (x,q),v)) =
      tipDifferential 3 ⟨0,0,0,-(3*q)/2⟩ :=
  actual_outer_exit_representatives_differ_by_tip m x q u v

def alignedDirectOuterTransfer (ħ c : ℝ) (a b w : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ₁ ψ₂ ψd : UVEndpoint→ℝ) (f : Wave) : Wave :=
  boundaryPhaseUnitary ħ (secondExitPhase c b hc ψ₂-directExitPhase c w hc ψd)
    (by unfold secondExitPhase directExitPhase; fun_prop)
    (actualDirectDressedUnitary ħ c w hc ψd
      (boundaryPhaseUnitary ħ (directEntrancePhase c w hc ψd-actualEntrancePhase c a hc ψ₁)
        (by unfold directEntrancePhase actualEntrancePhase; fun_prop) f))

theorem actual_direct_transfer_after_outer_phase_alignment (ħ c : ℝ) (a b w : RegisteredOpenHinge→ℝ)
    (hc : 0<c) (ψ₁ ψ₂ ψd : UVEndpoint→ℝ) (f : Wave) :
    alignedDirectOuterTransfer ħ c a b w hc ψ₁ ψ₂ ψd f =
      boundaryPhaseUnitary ħ (secondExitPhase c b hc ψ₂) (by unfold secondExitPhase; fun_prop)
        (reducedUnitary ħ (directSourceStep c hc).tau
          (boundaryPhaseUnitary ħ (-actualEntrancePhase c a hc ψ₁)
            (by unfold actualEntrancePhase; fun_prop) f)) := by
  let X := actualEntrancePhase c a hc ψ₁
  let Y := secondExitPhase c b hc ψ₂
  let A := directEntrancePhase c w hc ψd
  let B := directExitPhase c w hc ψd
  let t := (directSourceStep c hc).tau
  have x : Continuous X := by unfold X actualEntrancePhase; fun_prop
  have y : Continuous Y := by unfold Y secondExitPhase; fun_prop
  have aa : Continuous A := by unfold A directEntrancePhase; fun_prop
  have bb : Continuous B := by unfold B directExitPhase; fun_prop
  change boundaryPhaseLp ħ (Y-B) (y.sub bb) (boundaryPhaseLp ħ B bb (reducedUnitary ħ t
    (boundaryPhaseLp ħ (-A) aa.neg (boundaryPhaseLp ħ (A-X) (aa.sub x) f)))) =
    boundaryPhaseLp ħ Y y (reducedUnitary ħ t (boundaryPhaseLp ħ (-X) x.neg f))
  rw [measured_boundary_phase_lp_add ħ (-A) (A-X) aa.neg (aa.sub x),
    measured_boundary_phase_lp_add ħ (Y-B) B (y.sub bb) bb]
  have E : -A+(A-X)=-X := by funext q; simp; ring
  have L : Y-B+B=Y := sub_add_cancel Y B
  simp only [E,L]

theorem actual_subdivision_distinguishes_aligned_mod_scalar (ħ c : ℝ)
    (a b w : RegisteredOpenHinge→ℝ) (hh : 0<ħ) (hc : 0<c)
    (ψ₁ ψ₂ ψd : UVEndpoint→ℝ) (z : ℂ) :
    ∃ f : Wave, actualSecondDressedUnitary ħ c b hc ψ₂
        (actualInsertedCutExchange ħ c a b hc ψ₁ ψ₂ (actualRefDressedUnitary ħ c a hc ψ₁ f)) ≠
      z•alignedDirectOuterTransfer ħ c a b w hc ψ₁ ψ₂ ψd f := by
  obtain ⟨g,hg⟩ := actual_free_intervals_distinguish_mod_scalar ħ _ _ hh
    (actual_chronological_subdivision_defect c hc) z
  let X := actualEntrancePhase c a hc ψ₁
  let Y := secondExitPhase c b hc ψ₂
  have x : Continuous X := by unfold X actualEntrancePhase; fun_prop
  have y : Continuous Y := by unfold Y secondExitPhase; fun_prop
  let DX := boundaryPhaseUnitary ħ (-X) x.neg
  let DY := boundaryPhaseUnitary ħ Y y
  refine ⟨DX.symm g,?_⟩
  rw [actual_consecutive_dressed_composition,actual_direct_transfer_after_outer_phase_alignment]
  change DY (reducedUnitary ħ ((secondSourceStep c hc).tau+(sourceReferenceStep c hc).tau) (DX (DX.symm g))) ≠
    z•DY (reducedUnitary ħ (directSourceStep c hc).tau (DX (DX.symm g)))
  rw [DX.apply_symm_apply,← DY.map_smul]
  exact fun E => hg (DY.injective E)

theorem actual_subdivision_distinguishes_aligned_l2_transfers (ħ c : ℝ)
    (a b w : RegisteredOpenHinge→ℝ) (hh : 0<ħ) (hc : 0<c)
    (ψ₁ ψ₂ ψd : UVEndpoint→ℝ) :
    ∃ f : Wave, actualSecondDressedUnitary ħ c b hc ψ₂
        (actualInsertedCutExchange ħ c a b hc ψ₁ ψ₂ (actualRefDressedUnitary ħ c a hc ψ₁ f)) ≠
      alignedDirectOuterTransfer ħ c a b w hc ψ₁ ψ₂ ψd f := by
  simpa only [one_smul] using actual_subdivision_distinguishes_aligned_mod_scalar ħ c a b w hh hc ψ₁ ψ₂ ψd 1

#print axioms actual_outer_exit_representatives_differ_by_tip
#print axioms actual_chronological_subdivision_defect
#print axioms actual_free_intervals_distinguish_l2_waves
#print axioms actual_subdivision_distinguishes_aligned_l2_transfers
#print axioms actual_subdivision_distinguishes_aligned_mod_scalar
end
end SAQG.Causal.FacetTransport
