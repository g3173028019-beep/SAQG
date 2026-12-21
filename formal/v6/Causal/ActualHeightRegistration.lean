import Causal.ActualOpenPoleSchlafli

/-! Actual real-height registrations obtained by moving the two true
tips along the same nonsymmetric source clock. The merged cut reads
literally agree, not merely up to a relabeling. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 420000

def realHeightPoint (x y : ℝ) : TentVertex→ℝ×ℝ×ℝ×ℝ
  | .old => (x,0,0,0)
  | .new => (y,0,0,0)
  | .shell i => obliqueReferencePoint ℝ (.shell i)

def realHeightSq (x y : ℝ) (i j : TentVertex) : ℝ :=
  let u := realHeightPoint x y i
  let v := realHeightPoint x y j
  referenceMetric (u.1-v.1,u.2.1-v.2.1,u.2.2.1-v.2.2.1,u.2.2.2-v.2.2.2)
    (u.1-v.1,u.2.1-v.2.1,u.2.2.1-v.2.2.1,u.2.2.2-v.2.2.2)

private def heightDelta (x y : ℝ) (i j : TentVertex) : ℝ :=
  realHeightSq x y i j-(referenceSquared ℚ i j:ℝ)

def heightRegistration (x y : ℝ) : NorthLengthVariation :=
  ![heightDelta x y .old .new,
    heightDelta x y .old (.shell .E₁),heightDelta x y .old (.shell .E₂),heightDelta x y .old (.shell .E₃),
    heightDelta x y .old (.shell .U),heightDelta x y .old (.shell .V),
    heightDelta x y .new (.shell .E₁),heightDelta x y .new (.shell .E₂),heightDelta x y .new (.shell .E₃),
    heightDelta x y .new (.shell .U),heightDelta x y .new (.shell .V)]

private theorem real_height_point_continuous (i : TentVertex) :
    Continuous (fun p : ℝ×ℝ => realHeightPoint p.1 p.2 i) := by
  cases i with
  | old => exact continuous_fst.prodMk continuous_const
  | new => exact continuous_snd.prodMk continuous_const
  | shell l => exact continuous_const

theorem real_height_sq_continuous (i j : TentVertex) :
    Continuous (fun p : ℝ×ℝ => realHeightSq p.1 p.2 i j) := by
  let u (p : ℝ×ℝ) := realHeightPoint p.1 p.2 i
  let v (p : ℝ×ℝ) := realHeightPoint p.1 p.2 j
  let d (p : ℝ×ℝ) := ((u p).1-(v p).1,(u p).2.1-(v p).2.1,
    (u p).2.2.1-(v p).2.2.1,(u p).2.2.2-(v p).2.2.2)
  have U : Continuous u := real_height_point_continuous i
  have V : Continuous v := real_height_point_continuous j
  have D : Continuous d :=
    (U.fst.sub V.fst).prodMk ((U.snd.fst.sub V.snd.fst).prodMk
      ((U.snd.snd.fst.sub V.snd.snd.fst).prodMk (U.snd.snd.snd.sub V.snd.snd.snd)))
  have M : Continuous (fun w : ℝ×ℝ×ℝ×ℝ => referenceMetric w w) := by
    unfold referenceMetric referenceTiltForm obliqueEuclidean
    fun_prop
  exact M.comp D

theorem actual_height_registration_continuous :
    Continuous (fun p : ℝ×ℝ => heightRegistration p.1 p.2) := by
  apply continuous_pi
  intro i
  have H (a b : TentVertex) : Continuous (fun p : ℝ×ℝ => heightDelta p.1 p.2 a b) :=
    (real_height_sq_continuous a b).sub continuous_const
  fin_cases i
  · exact H .old .new
  · exact H .old (.shell .E₁)
  · exact H .old (.shell .E₂)
  · exact H .old (.shell .E₃)
  · exact H .old (.shell .U)
  · exact H .old (.shell .V)
  · exact H .new (.shell .E₁)
  · exact H .new (.shell .E₂)
  · exact H .new (.shell .E₃)
  · exact H .new (.shell .U)
  · exact H .new (.shell .V)

private def liftHeightRat (w : ℚ×ℚ×ℚ×ℚ) : ℝ×ℝ×ℝ×ℝ := (w.1,w.2.1,w.2.2.1,w.2.2.2)

private theorem height_metric_cast (u v : ℚ×ℚ×ℚ×ℚ) :
    referenceMetric (liftHeightRat u) (liftHeightRat v)=((referenceMetric u v:ℚ):ℝ) := by
  unfold liftHeightRat referenceMetric obliqueEuclidean referenceTiltForm referenceAlpha
  push_cast
  rfl

theorem actual_height_sq_rat_cast (s : ActualChronologicalSpan) (i j : TentVertex) :
    realHeightSq (chronOld s) (chronNew s) i j=(chronSq s i j:ℝ) := by
  have L (k : TentVertex) :
      realHeightPoint (chronOld s) (chronNew s) k=liftHeightRat (chronPoint s k) := by
    cases k with
    | old => simp [realHeightPoint,chronPoint,liftHeightRat]
    | new => simp [realHeightPoint,chronPoint,liftHeightRat]
    | shell l => cases l <;> norm_num [realHeightPoint,chronPoint,liftHeightRat,obliqueReferencePoint]
  unfold realHeightSq chronSq
  rw [L,L,← height_metric_cast]
  simp only [liftHeightRat,Rat.cast_sub]

theorem actual_height_registration_reads_concrete (s : ActualChronologicalSpan) :
    heightRegistration (chronOld s) (chronNew s)=chronReference s := by
  have H (i j : TentVertex) : heightDelta (chronOld s) (chronNew s) i j =
      ((chronSq s i j-referenceSquared ℚ i j:ℚ):ℝ) := by
    simp only [heightDelta,actual_height_sq_rat_cast,Rat.cast_sub]
  funext i
  fin_cases i
  · exact H .old .new
  · exact H .old (.shell .E₁)
  · exact H .old (.shell .E₂)
  · exact H .old (.shell .E₃)
  · exact H .old (.shell .U)
  · exact H .old (.shell .V)
  · exact H .new (.shell .E₁)
  · exact H .new (.shell .E₂)
  · exact H .new (.shell .E₃)
  · exact H .new (.shell .U)
  · exact H .new (.shell .V)

theorem actual_inserted_height_leg_table (x b y : ℝ) (i : Link) :
    realHeightSq x b .new (.shell i)=realHeightSq b y .old (.shell i) := rfl

#print axioms actual_height_registration_continuous
#print axioms actual_height_registration_reads_concrete
#print axioms actual_inserted_height_leg_table
end
end SAQG.Causal.FacetTransport
