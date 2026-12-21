import Causal.ActualAllHeightExteriorGap

/-! The tested exterior ray norms reduce to 3-face Gram determinants
of the exact source points, not signs inferred from a Lorentz gap. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 650000

abbrev HeightVector := ℝ×ℝ×ℝ×ℝ

def triangleGramDet (u v r : HeightVector) : ℝ :=
  let a := referenceMetric u u
  let b := referenceMetric v v
  let c := referenceMetric r r
  let d := referenceMetric u v
  let e := referenceMetric u r
  let f := referenceMetric v r
  a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2

def heightTripleGram (w : Fin 3→HeightVector) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => referenceMetric (w i) (w j)

theorem actual_height_metric_symm (u v : HeightVector) : referenceMetric u v=referenceMetric v u := by
  unfold referenceMetric obliqueEuclidean referenceTiltForm
  ring

theorem actual_height_triple_det (u v r : HeightVector) :
    (heightTripleGram ![u,v,r]).det=triangleGramDet u v r := by
  rw [Matrix.det_fin_three]
  have H0 : (![u,v,r] : Fin 3→HeightVector) 0=u := rfl
  have H1 : (![u,v,r] : Fin 3→HeightVector) 1=v := rfl
  have H2 : (![u,v,r] : Fin 3→HeightVector) 2=r := rfl
  simp only [heightTripleGram,H0,H1,H2]
  rw [actual_height_metric_symm v u,actual_height_metric_symm r u,actual_height_metric_symm r v]
  unfold triangleGramDet
  ring

def actualExteriorVector (x y : ℝ) (h : RegisteredOpenHinge) (v : TentVertex) : HeightVector :=
  heightDifference (realHeightPoint x y v) (realHeightPoint x y h.base)

theorem actual_height_exterior_ray_det_factor (x y : ℝ) (h : RegisteredOpenHinge) (v : TentVertex)
    (P : registeredExteriorTangentDet (heightRegistration x y) h≠0) :
    let d := heightRegistration x y
    let U := actualExteriorVector x y h (.shell h.edge.first)
    let V := actualExteriorVector x y h (.shell h.edge.second)
    let R := actualExteriorVector x y h v
    registeredExteriorTangentDet d h*registeredExteriorGram d h v v=triangleGramDet U V R := by
  unfold registeredExteriorTangentDet registeredExteriorGram registeredExteriorTangentDetOf registeredExteriorGramOf at *
  simp only [actual_all_height_length_read,actual_height_metric_polarization] at *
  let U := actualExteriorVector x y h (.shell h.edge.first)
  let V := actualExteriorVector x y h (.shell h.edge.second)
  let R := actualExteriorVector x y h v
  let Δ := referenceMetric U U*referenceMetric V V-referenceMetric U V^2
  have HD : Δ≠0 := P
  change Δ*(referenceMetric R R-(referenceMetric V V*referenceMetric R U*referenceMetric U R-
      referenceMetric U V*(referenceMetric R U*referenceMetric V R+referenceMetric R V*referenceMetric U R)+
      referenceMetric U U*referenceMetric R V*referenceMetric V R)/Δ)=triangleGramDet U V R
  rw [actual_height_metric_symm R U,actual_height_metric_symm R V,mul_sub]
  have F (q : ℝ) : Δ*(q/Δ)=q := mul_div_cancel₀ q HD
  rw [F]
  unfold Δ triangleGramDet
  ring

theorem actual_height_exterior_ray_positive_of_face (x y : ℝ) (h : RegisteredOpenHinge) (v : TentVertex)
    (P : 0<registeredExteriorTangentDet (heightRegistration x y) h)
    (N : 0<triangleGramDet
      (actualExteriorVector x y h (.shell h.edge.first))
      (actualExteriorVector x y h (.shell h.edge.second))
      (actualExteriorVector x y h v)) :
    0<registeredExteriorGram (heightRegistration x y) h v v := by
  have E := actual_height_exterior_ray_det_factor x y h v P.ne'
  have J : 0<registeredExteriorTangentDet (heightRegistration x y) h*
      registeredExteriorGram (heightRegistration x y) h v v := by rw [E]; exact N
  exact pos_of_mul_pos_right J P.le

def actualCapOrderedVector (p : ℝ) (s : Bool×Fin 3) (i : Fin 3) : HeightVector :=
  uniformCapVector p s i

theorem actual_cap_ordered_Det_positive (p : ℝ) (s : Bool×Fin 3)
    (A : 1≤p) (B : p≤3) : 0<(heightTripleGram (actualCapOrderedVector p s)).det := by
  have E : (heightTripleGram (actualCapOrderedVector p s)).det=capMinorAt p s 2 := by
    rw [Matrix.det_fin_three]
    simp only [heightTripleGram,actualCapOrderedVector,capMinorAt,leadingSpatialMinor,uniformCapEntry]
    norm_num
    rw [actual_height_metric_symm (uniformCapVector p s 1) (uniformCapVector p s 0),
      actual_height_metric_symm (uniformCapVector p s 2) (uniformCapVector p s 0),
      actual_height_metric_symm (uniformCapVector p s 2) (uniformCapVector p s 1)]
    ring
  rw [E]
  exact lt_of_lt_of_le (by norm_num) (uniform_actual_cap_minor_bound s 2 A B)

theorem actual_cone_face_label_permutation (e : ShellEdge) (s : Bool×Fin 3) :
    s∈hingeCells (.old e) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, (![e.first,e.second,e.third s.1 s.2] : Fin 3→Link) i=uniformCapLink s (π i) := by
  revert e s
  decide +kernel

theorem actual_cone_third_ray_det_positive (p : ℝ) (e : ShellEdge) (s : Bool×Fin 3)
    (A : 1≤p) (B : p≤3) (H : s∈hingeCells (.old e)) :
    0<triangleGramDet (exteriorConePoint p e.first) (exteriorConePoint p e.second)
      (exteriorConePoint p (e.third s.1 s.2)) := by
  obtain ⟨π,E⟩ := actual_cone_face_label_permutation e s H
  have eq (i : Fin 3) : (![exteriorConePoint p e.first,exteriorConePoint p e.second,
      exteriorConePoint p (e.third s.1 s.2)] : Fin 3→HeightVector) i=actualCapOrderedVector p s (π i) := by
    change _ = exteriorConePoint p (uniformCapLink s (π i))
    rw [← E]
    fin_cases i <;> rfl
  rw [← actual_height_triple_det]
  have K : heightTripleGram ![exteriorConePoint p e.first,exteriorConePoint p e.second,
      exteriorConePoint p (e.third s.1 s.2)]=(heightTripleGram (actualCapOrderedVector p s)).submatrix π π := by
    ext i j
    simp only [heightTripleGram,Matrix.submatrix_apply,eq]
  rw [K,Matrix.det_submatrix_equiv_self]
  exact actual_cap_ordered_Det_positive p s A B

#print axioms actual_height_exterior_ray_det_factor
#print axioms actual_cap_ordered_Det_positive
#print axioms actual_cone_third_ray_det_positive
end
end SAQG.Causal.FacetTransport
