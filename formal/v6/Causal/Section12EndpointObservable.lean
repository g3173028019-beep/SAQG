import Causal.Section12BrokenEndpoint
import Causal.Section12Robertson
/-! The two actual refined path times are distinguished by the endpoint
commutator on every nonzero Schwartz probe, not merely by two scalar integrals. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter Complex
open scoped Topology
noncomputable section

def endpointBracket (h t : ℝ) (f : Test) := SY h t (SX f)-SX (SY h t f)

theorem separated_endpoint_brackets (h s t : ℝ) (H : h≠0) (L : s<t) {f : Test} (F : f≠0) :
    endpointBracket h s f≠endpointBracket h t f := by
  simp only [endpointBracket,endpoint_commutator_schwartz _ _ H]
  intro E
  have A : ((-I*(h:ℂ)*s)-(-I*h*t))•f=0 := by rw [sub_smul,E,sub_self]
  have J := (smul_eq_zero.mp A).resolve_right F
  have K : (-I*(h:ℂ))*((s:ℂ)-t)=0 := by rw [mul_sub];exact J
  have N : -I*(h:ℂ)≠0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr H)
  have C := (mul_eq_zero.mp K).resolve_left N
  exact L.ne (Complex.ofReal_inj.mp (sub_eq_zero.mp C))

theorem physical_broken_endpoint_bracket (c h : ℝ) (hc : 0<c) (H : h≠0) (a : RegisteredOpenHinge→ℝ) :
    ∀ᶠ b : ℝ in 𝓝 0,b≠0→∃ η : ℝ,0<η ∧ ∀ δ : ℝ,0<δ→δ<η →
      ∀ f : Test,f≠0→
        endpointBracket h (physicalLineInt c 0 0 2 (2+δ)+physicalLineInt c 0 0 (2+δ) (2+2*δ)) f ≠
        endpointBracket h (physicalLineInt c (-2*b) b 2 (2+δ)+physicalLineInt c ((2+2*δ)*b) (-b) (2+δ) (2+2*δ)) f := by
  filter_upwards [physical_broken_limit_strict c hc a] with b B n
  obtain ⟨η,E,F⟩:=B n
  exact ⟨η,E,fun δ d k f N=>separated_endpoint_brackets _ _ _ H (F δ d k).1 N⟩

#print axioms separated_endpoint_brackets
#print axioms physical_broken_endpoint_bracket
end
end SAQG.Causal.FacetTransport
