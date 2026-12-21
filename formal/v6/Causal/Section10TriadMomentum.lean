import Causal.Section10TriadJets

/-! Exact §10.5 matrix trace formula for the full spatial ADM momentum.
Arbitrary relative triad perturbations include tilts and antisymmetric
frame motion, and the full cofactor receives the actual derivative. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Causal.Section10
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
local notation "Triad" => Matrix (Fin 3) (Fin 3) ℝ

def triadCovectorPairing (A B : Triad) := (Aᵀ*B).trace
def actualOrientedTriadCurvature (e K : Triad) := K*(e⁻¹)ᵀ
def actualCofactorJet (e S : Triad) := e.det • ((e⁻¹)ᵀ * (S.trace • (1:Triad)-Sᵀ))
def actualMetricJet (e S : Triad) := e*(S+Sᵀ)*eᵀ

def actualSpatialMomentum (F : ℝ) (e K : Triad) : Triad :=
  (F * Real.sqrt (actualTriadMetric e).det) •
    ((actualTriadMetric e)⁻¹*K*(actualTriadMetric e)⁻¹ -
      (((actualTriadMetric e)⁻¹*K).trace) • (actualTriadMetric e)⁻¹)

theorem original_spatial_momentum_from_actual_cofactor_jets
    (F : ℝ) (e K S : Triad) (he : 0<e.det) (hK : Kᵀ=K) :
    -2*F*triadCovectorPairing (actualOrientedTriadCurvature e K) (actualCofactorJet e S) =
      (actualSpatialMomentum F e K * actualMetricJet e S).trace := by
  let c : Triad := e⁻¹
  let q : Triad := cᵀ*c
  let W : Triad := c*K*cᵀ
  let Z : Triad := S+Sᵀ
  have U : IsUnit e.det := isUnit_iff_ne_zero.mpr he.ne'
  have I₀ : c*e=1 := Matrix.nonsing_inv_mul _ U
  have I₁ : eᵀ*cᵀ=1 := by rw [← Matrix.transpose_mul,I₀,Matrix.transpose_one]
  have invq : (actualTriadMetric e)⁻¹=q := by
    rw [actualTriadMetric,Matrix.mul_inv_rev,← Matrix.transpose_nonsing_inv]
  have symW : Wᵀ=W := by
    simp [W,Matrix.transpose_mul,hK,Matrix.mul_assoc]
  have step : q*actualMetricJet e S = cᵀ*Z*eᵀ := by
    unfold q actualMetricJet Z
    calc
      _ = cᵀ*(c*e)*(S+Sᵀ)*eᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [I₀, Matrix.mul_one]
  have T₁ : (q*K).trace=W.trace := by
    change (cᵀ*c*K).trace=(c*K*cᵀ).trace
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  have T₂ : (q*actualMetricJet e S).trace=2*S.trace := by
    rw [step,Matrix.trace_mul_comm]
    rw [← Matrix.mul_assoc,I₁,Matrix.one_mul]
    simp [Z,Matrix.trace_add,Matrix.trace_transpose]
    ring
  have T₃ : (q*K*q*actualMetricJet e S).trace=(W*Z).trace := by
    rw [Matrix.mul_assoc (q*K),step]
    have Q : (q*K)*(cᵀ*Z*eᵀ)=cᵀ*W*Z*eᵀ := by simp only [q,W,Matrix.mul_assoc]
    rw [Q,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,I₁,Matrix.one_mul]
  have T₄ : (W*Z).trace=2*(W*Sᵀ).trace := by
    dsimp only [Z]
    rw [Matrix.mul_add,Matrix.trace_add]
    have Wₛ : (W*S).trace=(W*Sᵀ).trace := by
      rw [← Matrix.trace_transpose (W*S),Matrix.transpose_mul,symW,Matrix.trace_mul_comm]
    rw [Wₛ]
    ring
  have T₅ : triadCovectorPairing (actualOrientedTriadCurvature e K) (actualCofactorJet e S) =
      e.det * (S.trace*W.trace-(W*Sᵀ).trace) := by
    rw [triadCovectorPairing,actualOrientedTriadCurvature,actualCofactorJet,
      Matrix.transpose_mul,Matrix.transpose_transpose,hK,
      Matrix.mul_smul,← Matrix.mul_assoc,Matrix.trace_smul,smul_eq_mul]
    change e.det * (W * (S.trace • (1:Triad)-Sᵀ)).trace = _
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,
      Matrix.trace_smul,smul_eq_mul]
  rw [T₅, actualSpatialMomentum, positive_triad_proper_volume e he,invq,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    T₁,T₂,T₃,T₄]
  ring

theorem original_full_triad_momentum_with_true_derivatives
    (F : ℝ) (e K S : Triad) (he : 0<e.det) (hK : Kᵀ=K) :
    -2*F*triadCovectorPairing (actualOrientedTriadCurvature e K)
      (deriv (fun t => actualDensitizedCofactor (actualTriadPath e S t)) 0) =
      (actualSpatialMomentum F e K *
        deriv (fun t => actualTriadMetric (actualTriadPath e S t)) 0).trace := by
  rw [(actual_densitized_cofactor_first e S he.ne').deriv,
    (actual_triad_spatial_metric_first e S).deriv]
  exact original_spatial_momentum_from_actual_cofactor_jets F e K S he hK

theorem original_antisymmetric_frame_rate_has_no_spatial_momentum
    (F : ℝ) (e K S : Triad) (h : Sᵀ = -S) :
    (actualSpatialMomentum F e K * actualMetricJet e S).trace=0 := by
  simp [actualMetricJet,h]

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.original_spatial_momentum_from_actual_cofactor_jets
#print axioms SAQG.Causal.Section10.original_full_triad_momentum_with_true_derivatives
#print axioms SAQG.Causal.Section10.original_antisymmetric_frame_rate_has_no_spatial_momentum
