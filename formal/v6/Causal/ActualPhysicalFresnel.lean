import Causal.SourceReferenceCoefficient
import Causal.ActualDiagonalSchur
import Causal.Unitary

/-! The genuine stationary quadratic action on the actual physical
two-endpoint section at x=1,y=2. Both local endpoint phases are fixed by
the actual same-cut second variations; no cross-cut or multi-step
endpoint matching is postulated. -/
namespace SAQG.Causal.FacetTransport
open Filter Complex MeasureTheory ContinuousLinearMap
open scoped Topology FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2700000

def actualRefPhysicalQuadratic (c : ℝ) (a : RegisteredOpenHinge→ℝ) (ψ : UVEndpoint→ℝ)
    (qx qy : ℝ) : ℝ :=
  actualReducedSecond c a ψ (actualPhysicalUV (qx,qy)) (actualPhysicalUV (qx,qy))/2

def actualEntrancePhase (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ) (q : ℝ) : ℝ :=
  (1/(sourceReferenceStep c hc).tau-actualReducedSecond c a ψ oldUVImpulse oldUVImpulse)*q^2/2
def actualExitPhase (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (ψ : UVEndpoint→ℝ) (q : ℝ) : ℝ :=
  (4*actualReducedSecond c a ψ newUVImpulse newUVImpulse-1/(sourceReferenceStep c hc).tau)*q^2/2

theorem actual_source_reference_inverse_time (c : ℝ) (hc : 0<c) :
    1/(sourceReferenceStep c hc).tau=-2*(sourceReferenceStep c hc).mixed := by
  let W := sourceReferenceStep c hc
  change (1:ℝ)/(-(1:ℝ)/(1*2*W.mixed))=-2*W.mixed
  rw [one_mul]
  field_simp [W.mixed_neg.ne]

theorem actual_physical_quadratic_endpoint_phases (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (D : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) (qx qy : ℝ) :
    actualRefPhysicalQuadratic c a ψ qx qy=actualExitPhase c a hc ψ qy-actualEntrancePhase c a hc ψ qx+
      (qy-qx)^2/(2*(sourceReferenceStep c hc).tau) := by
  let H := actualReducedSecond c a ψ
  let W := sourceReferenceStep c hc
  have E : actualPhysicalUV (qx,qy)=qx•oldUVImpulse+(2*qy)•newUVImpulse := by
    ext <;> simp [actualPhysicalUV,oldUVImpulse,newUVImpulse]
  have M : H newUVImpulse oldUVImpulse=W.mixed :=
    (actual_mixed_is_reduced_second c a ψ Z D S).symm.trans
      (exact_actual_reduced_source_mixed c a hc ψ Z D S)
  have N : H oldUVImpulse newUVImpulse=W.mixed :=
    (exact_actual_reduced_second_symmetric c a hc ψ Z D S _ _).trans M
  have I : (1:ℝ)/W.tau=-2*W.mixed := actual_source_reference_inverse_time c hc
  unfold actualRefPhysicalQuadratic actualExitPhase actualEntrancePhase
  rw [E]
  change H (qx•oldUVImpulse+(2*qy)•newUVImpulse) (qx•oldUVImpulse+(2*qy)•newUVImpulse)/2 =
    (4*H newUVImpulse newUVImpulse-1/W.tau)*qy^2/2-
    (1/W.tau-H oldUVImpulse oldUVImpulse)*qx^2/2+(qy-qx)^2/(2*W.tau)
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,M,N,I]
  have R : (qy-qx)^2/(2*W.tau)=(1/W.tau)*(qy-qx)^2/2 := by
    rw [div_mul_eq_div_div_swap]
    ring
  rw [R,I]
  ring

def boundaryTimePhase (ħ : ℝ) (G : ℝ→ℝ) (q : ℝ) : ℂ :=
  exp ((↑(G q/ħ):ℂ)*I)

theorem boundary_time_phase_norm (ħ : ℝ) (G : ℝ→ℝ) (q : ℝ) :
    ‖boundaryTimePhase ħ G q‖=1 := norm_exp_ofReal_mul_I _

theorem boundary_time_phase_neg (ħ : ℝ) (G : ℝ→ℝ) (q : ℝ) :
    boundaryTimePhase ħ G q*boundaryTimePhase ħ (-G) q=1 := by
  unfold boundaryTimePhase
  rw [← Complex.exp_add,← Complex.exp_zero]
  congr 1
  change (↑(G q/ħ):ℂ)*I+(↑((-G q)/ħ):ℂ)*I=0
  push_cast
  ring

private theorem boundary_phase_mem (ħ : ℝ) {G : ℝ→ℝ} (hG : Continuous G) (f : Wave) :
    MemLp (fun q => boundaryTimePhase ħ G q*f q) 2 := by
  have M : Measurable (boundaryTimePhase ħ G) := by
    unfold boundaryTimePhase
    fun_prop
  have A := M.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  apply (memLp_congr_norm A (Lp.aestronglyMeasurable f) ?_).2 (Lp.memLp f)
  exact Filter.Eventually.of_forall (fun q => by simp [boundary_time_phase_norm])

def boundaryPhaseLp (ħ : ℝ) (G : ℝ→ℝ) (hG : Continuous G) (f : Wave) : Wave :=
  (boundary_phase_mem ħ hG f).toLp (fun q => boundaryTimePhase ħ G q*f q)

theorem boundary_phase_lp_ae (ħ : ℝ) (G : ℝ→ℝ) (hG : Continuous G) (f : Wave) :
    ⇑(boundaryPhaseLp ħ G hG f)=ᵐ[volume] fun q => boundaryTimePhase ħ G q*f q :=
  (boundary_phase_mem ħ hG f).coeFn_toLp

private theorem boundary_phase_lp_inv (ħ : ℝ) (G : ℝ→ℝ) (hG : Continuous G) (f : Wave) :
    boundaryPhaseLp ħ (-G) hG.neg (boundaryPhaseLp ħ G hG f)=f := by
  apply Lp.ext
  filter_upwards [boundary_phase_lp_ae ħ (-G) hG.neg (boundaryPhaseLp ħ G hG f),
    boundary_phase_lp_ae ħ G hG f] with q A B
  rw [A,B,← mul_assoc,mul_comm (boundaryTimePhase ħ (-G) q),boundary_time_phase_neg,one_mul]

def boundaryPhaseUnitary (ħ : ℝ) (G : ℝ→ℝ) (hG : Continuous G) : Wave ≃ₗᵢ[ℂ] Wave where
  toFun := boundaryPhaseLp ħ G hG
  invFun := boundaryPhaseLp ħ (-G) hG.neg
  left_inv := boundary_phase_lp_inv ħ G hG
  right_inv := by
    intro f
    simpa only [neg_neg] using boundary_phase_lp_inv ħ (-G) hG.neg f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [boundary_phase_lp_ae ħ G hG (f+g),boundary_phase_lp_ae ħ G hG f,
      boundary_phase_lp_ae ħ G hG g,Lp.coeFn_add f g,Lp.coeFn_add (boundaryPhaseLp ħ G hG f)
        (boundaryPhaseLp ħ G hG g)] with q A B C D E
    rw [A,D,E]
    change boundaryTimePhase ħ G q*(f q+g q)=boundaryPhaseLp ħ G hG f q+boundaryPhaseLp ħ G hG g q
    rw [B,C,mul_add]
  map_smul' b f := by
    apply Lp.ext
    filter_upwards [boundary_phase_lp_ae ħ G hG (b•f),boundary_phase_lp_ae ħ G hG f,
      Lp.coeFn_smul b f,Lp.coeFn_smul b (boundaryPhaseLp ħ G hG f)] with q A B C D
    simp [A,B,C,D,smul_eq_mul,mul_left_comm]
  norm_map' f := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [boundary_phase_lp_ae ħ G hG f] with q A
    simp [A,boundary_time_phase_norm]

def actualRefDressedUnitary (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) : Wave ≃ₗᵢ[ℂ] Wave :=
  (boundaryPhaseUnitary ħ (-actualEntrancePhase c a hc ψ) (by unfold actualEntrancePhase; fun_prop)).trans
    ((reducedUnitary ħ (sourceReferenceStep c hc).tau).trans
      (boundaryPhaseUnitary ħ (actualExitPhase c a hc ψ) (by unfold actualExitPhase; fun_prop)))

def actualAbelFrequency (ħ τ ε k : ℝ) : ℂ :=
  exp (-dampCoefficient ħ τ ε*(↑(2*Real.pi*ħ*k):ℂ)^2)

theorem actual_abel_zero_frequency_is_spectral_step (ħ τ k : ℝ) :
    actualAbelFrequency ħ τ 0 k=phase ħ τ k := by
  unfold actualAbelFrequency dampCoefficient phase
  congr 1
  push_cast
  ring

theorem actual_abel_inverse_fourier (ħ τ ε q : ℝ) (hh : 0<ħ) :
    𝓕⁻ (actualAbelFrequency ħ τ ε) q = momentumAbel ħ τ ε q := by
  let d : ℝ := 2*Real.pi*ħ
  let G : ℝ→ℂ := fun p => exp (I*((q/ħ:ℝ):ℂ)*p)*exp (-dampCoefficient ħ τ ε*(p:ℂ)^2)
  have hd : 0<d := by unfold d; positivity
  have H : (fun k : ℝ => exp ((↑(2*Real.pi*inner ℝ k q):ℂ)*I) • actualAbelFrequency ħ τ ε k) =
      fun k => G (d*k) := by
    funext k
    rw [Real.inner_apply]
    unfold G actualAbelFrequency d
    simp only [smul_eq_mul]
    have E : (↑(2*Real.pi*(k*q)):ℂ)*I=I*(↑(q/ħ):ℂ)*(↑(2*Real.pi*ħ*k):ℂ) := by
      push_cast
      have n : (ħ:ℂ)≠0 := ofReal_ne_zero.2 hh.ne'
      field_simp [n]
    rw [E]
  rw [Real.fourierInv_eq',H,Measure.integral_comp_mul_left G d,abs_of_pos (inv_pos.2 hd)]
  unfold momentumAbel
  change (d⁻¹:ℝ) • (∫ p, G p)=(∫ p, G p)/(d:ℂ)
  rw [Complex.real_smul]
  push_cast
  ring

def actualRefDampedDressedKernel (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (ψ : UVEndpoint→ℝ) (qx qy ε : ℝ) : ℂ :=
  (boundaryTimePhase ħ (actualExitPhase c a hc ψ) qy*
    boundaryTimePhase ħ (-actualEntrancePhase c a hc ψ) qx)*
      𝓕⁻ (actualAbelFrequency ħ (sourceReferenceStep c hc).tau ε) (qy-qx)

theorem actual_ref_dressed_abel_limit (ħ c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c) (hh : 0<ħ)
    (ψ : UVEndpoint→ℝ) (Z : ψ 0=0) (D : ContDiffAt ℝ 1 ψ 0)
    (S : ∀ᶠ z in 𝓝 (0:UVEndpoint), actualSlicePole c a (z,ψ z)=0) (qx qy : ℝ) :
    Tendsto (actualRefDampedDressedKernel ħ c a hc ψ qx qy) (𝓝[>] (0:ℝ))
      (𝓝 (exp (I*(↑(actualRefPhysicalQuadratic c a ψ qx qy/ħ):ℂ)) /
        ((↑(2*Real.pi*ħ*(sourceReferenceStep c hc).tau:ℝ)*I)^(1/2:ℂ)))) := by
  let τ := (sourceReferenceStep c hc).tau
  let X := actualEntrancePhase c a hc ψ
  let Y := actualExitPhase c a hc ψ
  have H := kernel_limit_exact ħ τ (qy-qx) hh (sourceReferenceStep c hc).tau_pos
  have M := H.const_mul (boundaryTimePhase ħ Y qy*boundaryTimePhase ħ (-X) qx)
  have E : actualRefDampedDressedKernel ħ c a hc ψ qx qy =
      fun ε => (boundaryTimePhase ħ Y qy*boundaryTimePhase ħ (-X) qx)*momentumAbel ħ τ ε (qy-qx) := by
    funext ε
    unfold actualRefDampedDressedKernel
    rw [actual_abel_inverse_fourier _ _ _ _ hh]
  rw [E]
  have T : boundaryTimePhase ħ Y qy*boundaryTimePhase ħ (-X) qx*
      (exp (I*(↑(qy-qx):ℂ)^2/(2*(ħ:ℂ)*(τ:ℂ))) /
        ((↑(2*Real.pi*ħ*τ:ℝ)*I)^(1/2:ℂ))) =
      exp (I*(↑(actualRefPhysicalQuadratic c a ψ qx qy/ħ):ℂ)) /
        ((↑(2*Real.pi*ħ*τ:ℝ)*I)^(1/2:ℂ)) := by
    rw [← mul_div_assoc]
    congr 1
    unfold boundaryTimePhase
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    rw [actual_physical_quadratic_endpoint_phases c a hc ψ Z D S]
    change ((↑(Y qy/ħ):ℂ)*I+(↑((-X qx)/ħ):ℂ)*I)+I*(↑(qy-qx):ℂ)^2/(2*(ħ:ℂ)*(τ:ℂ)) =
      I*(↑((Y qy-X qx+(qy-qx)^2/(2*τ))/ħ:ℝ):ℂ)
    push_cast
    have h₁ : (ħ:ℂ)≠0 := ofReal_ne_zero.2 hh.ne'
    have h₂ : (τ:ℂ)≠0 := ofReal_ne_zero.2 (sourceReferenceStep c hc).tau_pos.ne'
    field_simp [h₁,h₂]
    ring
  simpa only [T] using M

#print axioms actual_physical_quadratic_endpoint_phases
#print axioms actualRefDressedUnitary
#print axioms actual_abel_inverse_fourier
#print axioms actual_ref_dressed_abel_limit
end
end SAQG.Causal.FacetTransport
