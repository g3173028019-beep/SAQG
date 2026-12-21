import Gravity.ReggeDistribution

/-! Pointwise smooth coordinate curvature on the manuscript's normal
ball. This is independent of all discrete or continuum-limit premises. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

abbrev MetricComponents := Fin 4 → Fin 4 → ℝ
abbrev FirstMetricJet := Fin 4 → MetricComponents
abbrev SecondMetricJet := Fin 4 → FirstMetricJet

def loweredFirstConnection (p : FirstMetricJet) (l i j : Fin 4) : ℝ :=
  (p i l j+p j l i-p l i j)/2

def raisedConnection (U : MetricComponents) (p : FirstMetricJet) (k i j : Fin 4) : ℝ :=
  ∑ l : Fin 4,U k l*loweredFirstConnection p l i j

def inverseFirstVariation (U : MetricComponents) (p : FirstMetricJet) (d k l : Fin 4) : ℝ :=
  -(∑ i : Fin 4,∑ j : Fin 4,U k i*p d i j*U j l)

def connectionQuadraticPart (U : MetricComponents) (p : FirstMetricJet) (d k i j : Fin 4) : ℝ :=
  ∑ l : Fin 4,inverseFirstVariation U p d k l*loweredFirstConnection p l i j

def linearRicci (U : MetricComponents) (H : SecondMetricJet) (i j : Fin 4) : ℝ :=
  ∑ k : Fin 4, (raisedConnection U (H k) k i j-raisedConnection U (H j) k i k)

def quadraticRicci (U : MetricComponents) (p : FirstMetricJet) (i j : Fin 4) : ℝ :=
  ∑ k : Fin 4, (connectionQuadraticPart U p k k i j-connectionQuadraticPart U p j k i k+
    ∑ l : Fin 4, (raisedConnection U p k k l*raisedConnection U p l i j-
      raisedConnection U p k j l*raisedConnection U p l i k))

def smoothScalarDensity (μ : ℝ) (U : MetricComponents) (p : FirstMetricJet)
    (H : SecondMetricJet) : ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4, μ*U i j*(linearRicci U H i j+quadraticRicci U p i j)

def flatScalarDensity (μ₀ : ℝ) (U₀ : MetricComponents) (H : SecondMetricJet) : ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4, μ₀*U₀ i j*linearRicci U₀ H i j

private theorem abs_sub_le_add' (x y : ℝ) : |x-y|≤|x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

private theorem abs_sum4_bound (x : Fin 4 → ℝ) (B : ℝ) (h : ∀ i, |x i|≤B) :
    |∑ i : Fin 4,x i|≤4*B := by
  calc
    _ ≤ ∑ i : Fin 4,|x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4,B := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem loweredFirstConnection_bound (p : FirstMetricJet) (D : ℝ)
    (h : ∀ d i j,|p d i j|≤D) (l i j : Fin 4) :
    |loweredFirstConnection p l i j|≤3*D/2 := by
  unfold loweredFirstConnection
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ |p i l j+p j l i|+|p l i j| := abs_sub_le_add' _ _
    _ ≤ |p i l j|+|p j l i|+|p l i j| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith [h i l j,h j l i,h l i j]

theorem raisedConnection_bound (U : MetricComponents) (p : FirstMetricJet)
    (K D : ℝ) (hK : 0≤K) (hU : ∀ i j,|U i j|≤K)
    (hp : ∀ d i j,|p d i j|≤D) (k i j : Fin 4) :
    |raisedConnection U p k i j|≤6*K*D := by
  have h := abs_sum4_bound (fun l => U k l*loweredFirstConnection p l i j) (K*(3*D/2)) (fun l => by
    rw [abs_mul]
    exact mul_le_mul (hU k l) (loweredFirstConnection_bound p D hp l i j) (abs_nonneg _) hK)
  simpa only [raisedConnection,show 4*(K*(3*D/2))=6*K*D by ring] using h

theorem inverseFirstVariation_bound (U : MetricComponents) (p : FirstMetricJet)
    (K D : ℝ) (hK : 0≤K) (hD : 0≤D) (hU : ∀ i j,|U i j|≤K)
    (hp : ∀ d i j,|p d i j|≤D) (d k l : Fin 4) :
    |inverseFirstVariation U p d k l|≤16*K^2*D := by
  have hInner (i : Fin 4) := abs_sum4_bound (fun j => U k i*p d i j*U j l) (K*D*K) (fun j => by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hU k i) (hp d i j) (abs_nonneg _) hK)
      (hU j l) (abs_nonneg _) (mul_nonneg hK hD))
  simpa only [inverseFirstVariation,abs_neg,show 4*(4*(K*D*K))=16*K^2*D by ring]
    using abs_sum4_bound _ _ hInner

theorem connectionQuadraticPart_bound (U : MetricComponents) (p : FirstMetricJet)
    (K D : ℝ) (hK : 0≤K) (hD : 0≤D) (hU : ∀ i j,|U i j|≤K)
    (hp : ∀ d i j,|p d i j|≤D) (d k i j : Fin 4) :
    |connectionQuadraticPart U p d k i j|≤96*K^2*D^2 := by
  have h := abs_sum4_bound (fun l => inverseFirstVariation U p d k l*loweredFirstConnection p l i j)
    (16*K^2*D*(3*D/2)) (fun l => by
      rw [abs_mul]
      exact mul_le_mul (inverseFirstVariation_bound U p K D hK hD hU hp d k l)
        (loweredFirstConnection_bound p D hp l i j) (abs_nonneg _) (by positivity))
  simpa only [connectionQuadraticPart,show 4*(16*K^2*D*(3*D/2))=96*K^2*D^2 by ring] using h

theorem quadraticRicci_bound (U : MetricComponents) (p : FirstMetricJet)
    (K D : ℝ) (hK : 0≤K) (hD : 0≤D) (hU : ∀ i j,|U i j|≤K)
    (hp : ∀ d i j,|p d i j|≤D) (i j : Fin 4) :
    |quadraticRicci U p i j|≤1920*K^2*D^2 := by
  unfold quadraticRicci
  have hC := connectionQuadraticPart_bound U p K D hK hD hU hp
  have hΓ := raisedConnection_bound U p K D hK hU hp
  have hp4 (k l : Fin 4) : |raisedConnection U p k k l*raisedConnection U p l i j-
      raisedConnection U p k j l*raisedConnection U p l i k|≤72*K^2*D^2 := by
    calc
      _ ≤ |raisedConnection U p k k l*raisedConnection U p l i j|+
          |raisedConnection U p k j l*raisedConnection U p l i k| := abs_sub_le_add' _ _
      _ ≤ (6*K*D)*(6*K*D)+(6*K*D)*(6*K*D) := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul (hΓ k k l) (hΓ l i j) (abs_nonneg _) (by positivity))
          (mul_le_mul (hΓ k j l) (hΓ l i k) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hn (k : Fin 4) : |connectionQuadraticPart U p k k i j-
      connectionQuadraticPart U p j k i k+∑ l : Fin 4,
        (raisedConnection U p k k l*raisedConnection U p l i j-
          raisedConnection U p k j l*raisedConnection U p l i k)| ≤480*K^2*D^2 := by
    calc
      _ ≤ (|connectionQuadraticPart U p k k i j|+|connectionQuadraticPart U p j k i k|)+
           |∑ l : Fin 4, (raisedConnection U p k k l*raisedConnection U p l i j-
              raisedConnection U p k j l*raisedConnection U p l i k)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub_le_add' _ _) le_rfl)
      _ ≤ (96*K^2*D^2+96*K^2*D^2)+4*(72*K^2*D^2) :=
        add_le_add (add_le_add (hC k k i j) (hC j k i k)) (abs_sum4_bound _ _ (hp4 k))
      _ = _ := by ring
  simpa only [show 4*(480*K^2*D^2)=1920*K^2*D^2 by ring] using abs_sum4_bound _ _ hn

theorem linearRicci_bound (U : MetricComponents) (H : SecondMetricJet)
    (K B : ℝ) (hK : 0≤K) (hU : ∀ i j,|U i j|≤K)
    (hH : ∀ d e i j,|H d e i j|≤B) (i j : Fin 4) :
    |linearRicci U H i j|≤48*K*B := by
  have h (d k i j : Fin 4) : |raisedConnection U (H d) k i j|≤6*K*B :=
    raisedConnection_bound U (H d) K B hK hU (hH d) k i j
  unfold linearRicci
  have hs := abs_sum4_bound _ (6*K*B+6*K*B) (fun k =>
    (abs_sub_le_add' _ _).trans (add_le_add (h k k i j) (h j k i k)))
  simpa only [show 4*(6*K*B+6*K*B)=48*K*B by ring] using hs

theorem linearRicci_sub (U V : MetricComponents) (H : SecondMetricJet) (i j : Fin 4) :
    linearRicci U H i j-linearRicci V H i j=linearRicci (U-V) H i j := by
  have h (d k i j : Fin 4) : raisedConnection U (H d) k i j-raisedConnection V (H d) k i j=
      raisedConnection (U-V) (H d) k i j := by
    simp only [raisedConnection,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  unfold linearRicci
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [←h k k i j,←h j k i k]
  ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
