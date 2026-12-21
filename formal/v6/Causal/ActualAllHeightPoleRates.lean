import Causal.ActualAllHeightInterior
import Causal.ChronologicalPoleArithmetic

/-! Real heights, actual differentiated length variables. We multiply
a pole-Gram velocity by the true positive width squared, obtaining
its six exact polynomial coefficients. This retains the singular
thin-width scale and does not approximate a derivative by interpolation. -/
namespace SAQG.Causal.FacetTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

def heightMarkSpan (b : Bool) : ActualChronologicalSpan := if b then .second else .direct
abbrev actualHeightControl (b : Bool) (k : Fin 3) : NorthLengthVariation := chronControl (heightMarkSpan b) k

def heightControlRat (b : Bool) (k : Fin 3) (j : Fin 11) : ℚ :=
  if j=chronControlSlot (heightMarkSpan b) k then 1 else 0

def heightEdgeVelRat (b : Bool) (k : Fin 3) : TentVertex→TentVertex→ℚ
  | .old,.new | .new,.old => heightControlRat b k 0
  | .old,.shell i | .shell i,.old => heightControlRat b k (oldLengthSlot i)
  | .new,.shell i | .shell i,.new => heightControlRat b k (newLengthSlot i)
  | _,_ => 0

def heightApexVelRat (b : Bool) (k : Fin 3) (i j : TentVertex) : ℚ :=
  (heightEdgeVelRat b k .old i+heightEdgeVelRat b k .old j-heightEdgeVelRat b k i j)/2

theorem actual_height_edge_velocity_cast (b : Bool) (k : Fin 3) (i j : TentVertex) :
    northLengthChange (actualHeightControl b k) i j=(heightEdgeVelRat b k i j:ℝ) := by
  cases i <;> cases j <;> simp [northLengthChange,heightEdgeVelRat,heightControlRat,chronControl]
  all_goals split <;> norm_num

theorem actual_height_apex_velocity_cast (b : Bool) (k : Fin 3) (i j : TentVertex) :
    poleApexSlope (actualHeightControl b k) i j=(heightApexVelRat b k i j:ℝ) := by
  unfold poleApexSlope heightApexVelRat
  push_cast
  simp only [actual_height_edge_velocity_cast]

def heightLeadReadRat (i : Link) : ℚ :=
  referenceMetric (obliqueReferencePoint ℚ (.shell i)) (1,0,0,0)

theorem actual_height_source_a :
    heightMetricA=(sourceReferenceARat:ℝ) := by
  rw [height_metric_a_value,exact_source_reference_parameters.2.2.1]
  norm_num

private theorem actual_height_lead_read_cast (i : Link) :
    referenceMetric (actualShellVector i) heightTangent=(heightLeadReadRat i:ℝ) := by
  cases i <;> norm_num [actualShellVector,heightTangent,heightLeadReadRat,obliqueReferencePoint,
    referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm]

private theorem actual_height_lead_read_reverse_cast (i : Link) :
    referenceMetric heightTangent (actualShellVector i)=(heightLeadReadRat i:ℝ) := by
  cases i <;> norm_num [actualShellVector,heightTangent,heightLeadReadRat,obliqueReferencePoint,
    referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm]

private theorem actual_pole_apex_lead_right (x y : ℝ) (i : Link) :
    poleApexOf (referenceVaried (heightRegistration x y)) (.shell i) .new =
      (y-x)*((heightLeadReadRat i:ℝ)-x*heightMetricA) := by
  unfold poleApexOf
  simp only [actual_all_height_length_read,actual_height_metric_polarization,actual_height_diff_old_shell,actual_height_diff_pole]
  rw [← actual_height_lead_read_cast]
  cases i <;>
    norm_num [heightShellApex,actualShellVector,heightPoleDifference,heightTangent,heightMetricA,
      obliqueReferencePoint,referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm] <;> ring

private theorem actual_pole_apex_lead_left (x y : ℝ) (i : Link) :
    poleApexOf (referenceVaried (heightRegistration x y)) .new (.shell i) =
      (y-x)*((heightLeadReadRat i:ℝ)-x*heightMetricA) := by
  unfold poleApexOf
  simp only [actual_all_height_length_read,actual_height_metric_polarization,actual_height_diff_old_shell,actual_height_diff_pole]
  rw [← actual_height_lead_read_reverse_cast]
  cases i <;>
    norm_num [heightShellApex,actualShellVector,heightPoleDifference,heightTangent,heightMetricA,
      obliqueReferencePoint,referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm] <;> ring

def heightRateBasis (x w : ℝ) : Fin 6→ℝ := ![1,x,w,x^2,x*w,w^2]

def heightRateEval (x w : ℝ) (f : Fin 6→ℚ) : ℝ :=
  (f 0:ℝ)+(f 1:ℝ)*x+(f 2:ℝ)*w+(f 3:ℝ)*x^2+(f 4:ℝ)*x*w+(f 5:ℝ)*w^2

def actualPoleRateCoeff (b : Bool) (k : Fin 3) (i j : Link) : Fin 6→ℚ :=
  let a := sourceReferenceARat
  let Li := heightLeadReadRat i
  let Lj := heightLeadReadRat j
  let v := heightApexVelRat b k
  let u := heightEdgeVelRat b k .old .new
  ![Li*Lj*u/a^2,-(Li+Lj)*u/a,
    -(v (.shell i) .new*Lj+Li*v .new (.shell j))/a,u,
    v (.shell i) .new+v .new (.shell j),v (.shell i) (.shell j)]

theorem actual_all_height_width_scaled_pole_gram_rate {x y : ℝ} (W : x<y) (b : Bool)
    (k : Fin 3) (i j : Link) :
    (y-x)^2*registeredPoleSlope (heightRegistration x y) (actualHeightControl b k) i j =
      heightRateEval x (y-x) (actualPoleRateCoeff b k i j) := by
  have A : (sourceReferenceARat:ℝ)≠0 := actual_height_source_a ▸ height_metric_a_pos.ne'
  have D : y-x≠0 := (sub_pos.2 W).ne'
  unfold registeredPoleSlope
  dsimp only
  rw [actual_pole_apex_lead_right,actual_pole_apex_lead_left,actual_all_height_length_read,actual_height_pole_norm]
  simp only [actual_height_apex_velocity_cast,actual_height_edge_velocity_cast,actual_height_source_a]
  unfold heightRateEval actualPoleRateCoeff
  simp only [Matrix.cons_val_zero]
  push_cast
  field_simp [A,D]
  ring

#print axioms actual_height_apex_velocity_cast
#print axioms actual_all_height_width_scaled_pole_gram_rate
end
end SAQG.Causal.FacetTransport
