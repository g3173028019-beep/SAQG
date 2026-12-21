import Causal.ActualAbelStrong

/-! Boundary exchange on the *verified actual* reference move. The same
stationary pole solves every fixed-open-anchor convention. The resulting
dressed transfers intertwine by their explicitly measured endpoint
quadratic rephasings, and the forward/backward exchanged composition is
exact. This does not presume a common phase for distinct actual moves. -/
namespace SAQG.Causal.FacetTransport
open Filter Complex MeasureTheory
open scoped Topology FourierTransform
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_reference_anchor_pole_eq (c : ℝ) (a b : RegisteredOpenHinge→ℝ) :
    actualPoleMap c a=ᶠ[𝓝 (0:NorthLengthVariation)] actualPoleMap c b := by
  have A := actual_anchored_pole_equation_neighborhood c a
  have B := actual_anchored_pole_equation_neighborhood c b
  filter_upwards [A,B] with d ha hb
  exact ha.trans hb.symm

theorem actual_reference_stationary_pole_anchor_exchange (c : ℝ) (a b : RegisteredOpenHinge→ℝ)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (D : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) :
    ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c b (z,ψ z)=0 := by
  have H := (actual_stationary_lift_derivative ψ 0 (D.differentiableAt (by norm_num))).continuousAt
  have H0 : actualStationaryLift ψ 0=0 := by simp [actualStationaryLift,Z]
  have E0 : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), actualPoleMap c a d=actualPoleMap c b d :=
    actual_reference_anchor_pole_eq c a b
  have T : ∀ᶠ z in 𝓝 (0:UVEndpoint),
      actualPoleMap c a (actualStationaryLift ψ z)=actualPoleMap c b (actualStationaryLift ψ z) :=
    H.eventually (by simpa only [H0] using E0)
  filter_upwards [T,S] with z E J
  exact E.symm.trans J

theorem actual_reference_common_stationary_section (c : ℝ) (hc : 0<c) :
    ∃ ψ : UVEndpoint→ℝ, ψ 0=0 ∧ ContDiffAt ℝ 1 ψ 0 ∧
      ∀ a : RegisteredOpenHinge→ℝ,
        ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0 := by
  obtain ⟨ψ,Z,D,S,_⟩ := actual_stationary_pole_section c (fun _ => 0) hc
  exact ⟨ψ,Z,D,fun a => actual_reference_stationary_pole_anchor_exchange c (fun _ => 0) a ψ Z D S⟩

theorem measured_boundary_phase_add (ħ : ℝ) (A B : ℝ→ℝ) (q : ℝ) :
    boundaryTimePhase ħ (A+B) q=boundaryTimePhase ħ A q*boundaryTimePhase ħ B q := by
  unfold boundaryTimePhase
  rw [← Complex.exp_add]
  congr 1
  change (↑((A q+B q)/ħ:ℝ):ℂ)*I=(↑(A q/ħ:ℝ):ℂ)*I+(↑(B q/ħ:ℝ):ℂ)*I
  rw [add_div,Complex.ofReal_add,add_mul]

theorem measured_boundary_phase_lp_add (ħ : ℝ) (A B : ℝ→ℝ)
    (hA : Continuous A) (hB : Continuous B) (f : Wave) :
    boundaryPhaseLp ħ A hA (boundaryPhaseLp ħ B hB f) =
      boundaryPhaseLp ħ (A+B) (hA.add hB) f := by
  apply Lp.ext
  filter_upwards [boundary_phase_lp_ae ħ A hA (boundaryPhaseLp ħ B hB f),
    boundary_phase_lp_ae ħ B hB f,boundary_phase_lp_ae ħ (A+B) (hA.add hB) f] with q E J K
  rw [E,J,K,measured_boundary_phase_add,mul_assoc]

private theorem actual_entrance_phase_cont (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ) :
    Continuous (actualEntrancePhase c a hc ψ) := by unfold actualEntrancePhase; fun_prop
private theorem actual_exit_phase_cont (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ) :
    Continuous (actualExitPhase c a hc ψ) := by unfold actualExitPhase; fun_prop

def sourceEntranceExchange (ħ c : ℝ) (a b : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ) :
    Wave ≃ₗᵢ[ℂ] Wave :=
  boundaryPhaseUnitary ħ (actualEntrancePhase c b hc ψ-actualEntrancePhase c a hc ψ)
    ((actual_entrance_phase_cont c b hc ψ).sub (actual_entrance_phase_cont c a hc ψ))

def sourceExitExchange (ħ c : ℝ) (a b : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ) :
    Wave ≃ₗᵢ[ℂ] Wave :=
  boundaryPhaseUnitary ħ (actualExitPhase c b hc ψ-actualExitPhase c a hc ψ)
    ((actual_exit_phase_cont c b hc ψ).sub (actual_exit_phase_cont c a hc ψ))

theorem actual_ref_transfer_boundary_exchange (ħ c : ℝ) (a b : RegisteredOpenHinge→ℝ)
    (hc : 0<c) (ψ : UVEndpoint→ℝ) (f : Wave) :
    actualRefDressedUnitary ħ c b hc ψ (sourceEntranceExchange ħ c a b hc ψ f) =
      sourceExitExchange ħ c a b hc ψ (actualRefDressedUnitary ħ c a hc ψ f) := by
  let Ax := actualEntrancePhase c a hc ψ
  let Bx := actualEntrancePhase c b hc ψ
  let Ay := actualExitPhase c a hc ψ
  let By := actualExitPhase c b hc ψ
  let t := (sourceReferenceStep c hc).tau
  have ax := actual_entrance_phase_cont c a hc ψ
  have bx := actual_entrance_phase_cont c b hc ψ
  have ay := actual_exit_phase_cont c a hc ψ
  have byc := actual_exit_phase_cont c b hc ψ
  change boundaryPhaseLp ħ By byc (reducedUnitary ħ t
    (boundaryPhaseLp ħ (-Bx) bx.neg (boundaryPhaseLp ħ (Bx-Ax) (bx.sub ax) f))) =
    boundaryPhaseLp ħ (By-Ay) (byc.sub ay) (boundaryPhaseLp ħ Ay ay
      (reducedUnitary ħ t (boundaryPhaseLp ħ (-Ax) ax.neg f)))
  rw [measured_boundary_phase_lp_add ħ (-Bx) (Bx-Ax) bx.neg (bx.sub ax),
    measured_boundary_phase_lp_add ħ (By-Ay) Ay (byc.sub ay) ay]
  have X : -Bx+(Bx-Ax)=-Ax := by funext q; simp; ring
  have Y : By-Ay+Ay=By := by simp
  simp only [X,Y]

/-- Transport forward in convention a, exchange the measured exit phase,
then undo the same move in convention b: exactly the entrance exchange. -/
theorem actual_ref_exchange_roundtrip (ħ c : ℝ) (a b : RegisteredOpenHinge→ℝ)
    (hc : 0<c) (ψ : UVEndpoint→ℝ) (f : Wave) :
    (actualRefDressedUnitary ħ c b hc ψ).symm
      (sourceExitExchange ħ c a b hc ψ (actualRefDressedUnitary ħ c a hc ψ f)) =
    sourceEntranceExchange ħ c a b hc ψ f := by
  rw [← actual_ref_transfer_boundary_exchange,LinearIsometryEquiv.symm_apply_apply]

theorem actual_ref_abel_boundary_exchange (ħ c : ℝ) (a b : RegisteredOpenHinge→ℝ)
    (hc : 0<c) (ψ : UVEndpoint→ℝ) (qx qy ε : ℝ) :
    actualRefDampedDressedKernel ħ c b hc ψ qx qy ε *
      boundaryTimePhase ħ (actualEntrancePhase c b hc ψ-actualEntrancePhase c a hc ψ) qx =
    boundaryTimePhase ħ (actualExitPhase c b hc ψ-actualExitPhase c a hc ψ) qy *
      actualRefDampedDressedKernel ħ c a hc ψ qx qy ε := by
  let Ax := actualEntrancePhase c a hc ψ
  let Bx := actualEntrancePhase c b hc ψ
  let Ay := actualExitPhase c a hc ψ
  let By := actualExitPhase c b hc ψ
  let J := 𝓕⁻ (actualAbelFrequency ħ (sourceReferenceStep c hc).tau ε) (qy-qx)
  change (boundaryTimePhase ħ By qy*boundaryTimePhase ħ (-Bx) qx*J)*
    boundaryTimePhase ħ (Bx-Ax) qx = boundaryTimePhase ħ (By-Ay) qy*
    (boundaryTimePhase ħ Ay qy*boundaryTimePhase ħ (-Ax) qx*J)
  have X : -Bx+(Bx-Ax)=-Ax := by funext q; simp; ring
  have Y : By-Ay+Ay=By := by simp
  have E := measured_boundary_phase_add ħ (-Bx) (Bx-Ax) qx
  have F := measured_boundary_phase_add ħ (By-Ay) Ay qy
  rw [X] at E
  rw [Y] at F
  calc
    _ = boundaryTimePhase ħ By qy*
        (boundaryTimePhase ħ (-Bx) qx*boundaryTimePhase ħ (Bx-Ax) qx)*J := by ring
    _ = _ := by rw [← E,F]; ring

#print axioms actual_reference_stationary_pole_anchor_exchange
#print axioms actual_reference_common_stationary_section
#print axioms actual_ref_transfer_boundary_exchange
#print axioms actual_ref_exchange_roundtrip
#print axioms actual_ref_abel_boundary_exchange
end
end SAQG.Causal.FacetTransport
