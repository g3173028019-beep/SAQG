import Causal.ActualAllHeightCellVolume
import Causal.ActualStrictLengthNeighborhood
import Causal.MiddleNormalCoordinateBridge

/-! Actual lateral line P(p)=(p,0,0,h+b p) in the same unit-radius
registered bipyramid (TeX 3793–3828). The finite Gram determinant
records the true d₊/d₋ factors for the true registered lateral lengths. No
lateral angular derivative, uniform thin-width branch, or lateral
Schur coefficient is asserted here. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology Matrix BigOperators
noncomputable section
set_option maxHeartbeats 3500000

def lateralPoint (x y q r : ℝ) : TentVertex→FlatWardVector
  | .old => (x,0,0,q)
  | .new => (y,0,0,r)
  | .shell i => actualShellVector i

def lateralSquared (x y q r : ℝ) (i j : TentVertex) : ℝ :=
  let v := heightDifference (lateralPoint x y q r i) (lateralPoint x y q r j)
  referenceMetric v v

private def lateralDelta (x y q r : ℝ) (i j : TentVertex) : ℝ :=
  lateralSquared x y q r i j-(referenceSquared ℚ i j:ℝ)

def lateralRegistration (x y q r : ℝ) : NorthLengthVariation :=
  let Z := lateralDelta x y q r
  ![Z .old .new,Z .old (.shell .E₁),Z .old (.shell .E₂),Z .old (.shell .E₃),
    Z .old (.shell .U),Z .old (.shell .V),Z .new (.shell .E₁),Z .new (.shell .E₂),
    Z .new (.shell .E₃),Z .new (.shell .U),Z .new (.shell .V)]

theorem lateral_registration_at_axis (x y : ℝ) :
    lateralRegistration x y 0 0=heightRegistration x y := rfl

private theorem lateral_squared_symmetric (x y q r : ℝ) (i j : TentVertex) :
    lateralSquared x y q r i j=lateralSquared x y q r j i := by
  unfold lateralSquared heightDifference referenceMetric referenceTiltForm obliqueEuclidean
  dsimp only
  ring

theorem actual_lateral_length_read (x y q r : ℝ) (i j : TentVertex) :
    referenceVaried (lateralRegistration x y q r) i j=lateralSquared x y q r i j := by
  let d := lateralRegistration x y q r
  let sq := lateralSquared x y q r
  have P : d 0=lateralDelta x y q r .old .new := rfl
  have O (l : Link) : d (oldLengthSlot l)=lateralDelta x y q r .old (.shell l) := by cases l <;> rfl
  have N (l : Link) : d (newLengthSlot l)=lateralDelta x y q r .new (.shell l) := by cases l <;> rfl
  have A : referenceVaried d .old .new=sq .old .new := by
    rw [referenceVaried,northLengthChange,P]
    unfold lateralDelta sq
    ring
  have B (l : Link) : referenceVaried d .old (.shell l)=sq .old (.shell l) := by
    rw [referenceVaried,northLengthChange,O]
    unfold lateralDelta sq
    ring
  have C (l : Link) : referenceVaried d .new (.shell l)=sq .new (.shell l) := by
    rw [referenceVaried,northLengthChange,N]
    unfold lateralDelta sq
    ring
  change referenceVaried d i j=sq i j
  cases i with
  | old =>
    cases j with
    | old => rw [referenceLength_diag]; simp [sq,lateralSquared,heightDifference,referenceMetric,obliqueEuclidean,referenceTiltForm]
    | new => exact A
    | shell l => exact B l
  | new =>
    cases j with
    | old => exact (referenceLength_symm _ _ _).trans (A.trans (lateral_squared_symmetric x y q r _ _))
    | new => rw [referenceLength_diag]; simp [sq,lateralSquared,heightDifference,referenceMetric,obliqueEuclidean,referenceTiltForm]
    | shell l => exact C l
  | shell k =>
    cases j with
    | old => exact (referenceLength_symm _ _ _).trans ((B k).trans (lateral_squared_symmetric x y q r _ _))
    | new => exact (referenceLength_symm _ _ _).trans ((C k).trans (lateral_squared_symmetric x y q r _ _))
    | shell l =>
      rw [varying_fixes_shell, ← varying_fixes_shell (heightRegistration x y), actual_all_height_length_read]
      rfl

private theorem lateral_sq_continuous (x y : ℝ) (i j : TentVertex) :
    Continuous (fun qr : ℝ×ℝ => lateralSquared x y qr.1 qr.2 i j) := by
  have P (k : TentVertex) : Continuous (fun qr : ℝ×ℝ => lateralPoint x y qr.1 qr.2 k) := by
    cases k <;> unfold lateralPoint <;> fun_prop
  have A := P i
  have B := P j
  unfold lateralSquared heightDifference referenceMetric referenceTiltForm obliqueEuclidean
  fun_prop

theorem actual_lateral_registration_continuous (x y : ℝ) :
    Continuous (fun qr : ℝ×ℝ => lateralRegistration x y qr.1 qr.2) := by
  apply continuous_pi
  intro i
  have H (a b : TentVertex) : Continuous (fun qr : ℝ×ℝ => lateralDelta x y qr.1 qr.2 a b) :=
    (lateral_sq_continuous x y a b).sub continuous_const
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

def lateralLineRegistration (x y h b : ℝ) : NorthLengthVariation :=
  lateralRegistration x y (h+b*x) (h+b*y)

def lateralCellSign (s : Bool×Fin 3) : ℝ := if s.1 then 1 else -1

def lateralCellCongruence (x y h b : ℝ) (s : Bool×Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  let σ := lateralCellSign s
  let Q := h+b*x
  let D := y-x
  !![(1+σ*b)*D,1-x-σ*Q,1-x-σ*Q,1-x-σ*Q;
      σ*b*D,1-σ*Q,-σ*Q,-σ*Q;
      0,0,1,0;
      0,0,0,1]

theorem actual_lateral_cell_congruence_det (x y h b : ℝ) (s : Bool×Fin 3) :
    (lateralCellCongruence x y h b s).det=(y-x)*(1-lateralCellSign s*h) := by
  let M := lateralCellCongruence x y h b s
  let σ := lateralCellSign s
  let Q := h+b*x
  let D := y-x
  have L : M.submatrix (3:Fin 4).succAbove (3:Fin 4).succAbove =
      (!![(1+σ*b)*D,1-x-σ*Q,1-x-σ*Q;σ*b*D,1-σ*Q,-σ*Q;0,0,1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have m0 : M 3 0=0 := rfl
  have m1 : M 3 1=0 := rfl
  have m2 : M 3 2=0 := rfl
  have m3 : M 3 3=1 := rfl
  change M.det=_
  rw [Matrix.det_succ_row M 3,Fin.sum_univ_four,m0,m1,m2,m3,L]
  norm_num
  rw [Matrix.det_fin_three]
  norm_num
  unfold Q D σ
  ring

private theorem lateral_metric_polarization (x y q r : ℝ) (a i j : TentVertex) :
    (lateralSquared x y q r a i+lateralSquared x y q r a j-lateralSquared x y q r i j)/2 =
      referenceMetric (heightDifference (lateralPoint x y q r i) (lateralPoint x y q r a))
        (heightDifference (lateralPoint x y q r j) (lateralPoint x y q r a)) := by
  unfold lateralSquared heightDifference referenceMetric referenceTiltForm obliqueEuclidean
  dsimp only
  ring

theorem actual_lateral_cell_metric_read (x y q r : ℝ) (s : Bool×Fin 3) (i j : Fin 4) :
    registeredCellEdgeGram (lateralRegistration x y q r) s i j =
      referenceMetric
        (heightDifference (lateralPoint x y q r (registeredCellFrame s i.succ)) (lateralPoint x y q r (registeredCellFrame s 0)))
        (heightDifference (lateralPoint x y q r (registeredCellFrame s j.succ)) (lateralPoint x y q r (registeredCellFrame s 0))) := by
  unfold registeredCellEdgeGram apexGram
  simp only [actual_lateral_length_read]
  exact lateral_metric_polarization _ _ _ _ _ _ _

theorem actual_lateral_cell_gram_congruence (x y h b : ℝ) (s : Bool×Fin 3) :
    registeredCellEdgeGram (lateralLineRegistration x y h b) s =
      (lateralCellCongruence x y h b s)ᵀ * registeredCellEdgeGram (heightRegistration 1 2) s *
        lateralCellCongruence x y h b s := by
  rcases s with ⟨k,l⟩
  ext i j
  simp only [lateralLineRegistration,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,
    actual_lateral_cell_metric_read,actual_registered_cell_metric_read]
  fin_cases i <;> fin_cases j <;> cases k <;>
    norm_num [lateralCellCongruence,lateralCellSign,registeredCellFrame,lateralPoint,actualShellVector,
      heightDifference,realHeightPoint,obliqueReferencePoint,referenceMetric,obliqueEuclidean,referenceTiltForm] <;> ring

theorem actual_lateral_cell_determinant_scales (x y h b : ℝ) (s : Bool×Fin 3) :
    (registeredCellEdgeGram (lateralLineRegistration x y h b) s).det =
      ((y-x)*(1-lateralCellSign s*h))^2*(registeredCellEdgeGram 0 s).det := by
  have R := actual_height_cell_det_scales 1 2 s
  norm_num at R
  rw [actual_lateral_cell_gram_congruence,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    actual_lateral_cell_congruence_det,R]
  ring

theorem actual_lateral_cell_volume_scales {x y h : ℝ} (b : ℝ) (W : x<y) (H : |h|<1) (s : Bool×Fin 3) :
    Real.sqrt (-(registeredCellEdgeGram (lateralLineRegistration x y h b) s).det) =
      (y-x)*(1-lateralCellSign s*h)*Real.sqrt (-(registeredCellEdgeGram 0 s).det) := by
  let d := (y-x)*(1-lateralCellSign s*h)
  have A : 0<1-lateralCellSign s*h := by
    have H' := abs_lt.mp H
    rcases s with ⟨k,l⟩
    cases k
    · change 0<1-(-1:ℝ)*h
      linarith [H'.1]
    · change 0<1-(1:ℝ)*h
      linarith [H'.2]
  have N : 0≤d := mul_nonneg (sub_nonneg.2 W.le) A.le
  rw [actual_lateral_cell_determinant_scales]
  change Real.sqrt (-(d^2*(registeredCellEdgeGram 0 s).det))=d*_
  rw [← mul_neg,Real.sqrt_mul (sq_nonneg d),Real.sqrt_sq N]

#print axioms actual_lateral_length_read
#print axioms actual_lateral_cell_gram_congruence
#print axioms actual_lateral_cell_volume_scales
end
end SAQG.Causal.FacetTransport
