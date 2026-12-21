import Causal.ActualMiddleCutFrames
import Causal.OrientedMiddleCutAdditivity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Explicit common Lorentz normal-plane chart constructed from the
actual ambient metric and a true tangent/two-ray frame. It reads both
the Schur-projected metric and the signs of the unprojected 4-volumes.
No rapidity branch, exterior angle equality, or cycle proof is stored as
part of the chart data. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 650000

def middleMetricLinear : FlatWardVector →ₗ[ℝ] FlatWardVector →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := referenceMetric a
      map_add' := by intro b c; simp only [referenceMetric,obliqueEuclidean,referenceTiltForm,Prod.fst_add,Prod.snd_add]; ring
      map_smul' := by intro k b; simp only [referenceMetric,obliqueEuclidean,referenceTiltForm,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    change referenceMetric (a+b) c=referenceMetric a c+referenceMetric b c
    simp only [referenceMetric,obliqueEuclidean,referenceTiltForm,Prod.fst_add,Prod.snd_add]
    ring
  map_smul' := by
    intro k a
    apply LinearMap.ext
    intro c
    change referenceMetric (k•a) c=k*referenceMetric a c
    simp only [referenceMetric,obliqueEuclidean,referenceTiltForm,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring

local notation "g₀" => middleMetricLinear

theorem middle_metric_symm (a b : FlatWardVector) : g₀ a b=g₀ b a := by
  change referenceMetric a b=referenceMetric b a
  unfold referenceMetric obliqueEuclidean
  ring

def middleTangentGram (a b : FlatWardVector) : ℝ := g₀ a a*g₀ b b-(g₀ a b)^2

def middleFirstProjectionCoeff (a b : FlatWardVector) : FlatWardVector→ₗ[ℝ]ℝ :=
  (middleTangentGram a b)⁻¹ • (g₀ b b • g₀ a - g₀ a b • g₀ b)

def middleSecondProjectionCoeff (a b : FlatWardVector) : FlatWardVector→ₗ[ℝ]ℝ :=
  (middleTangentGram a b)⁻¹ • (g₀ a a • g₀ b - g₀ a b • g₀ a)

def middleProjectedGram (a b : FlatWardVector) : FlatWardVector→ₗ[ℝ]FlatWardVector→ₗ[ℝ]ℝ :=
  g₀ - (middleFirstProjectionCoeff a b).smulRight (g₀ a) -
    (middleSecondProjectionCoeff a b).smulRight (g₀ b)

theorem middle_projected_gram_formula (a b r s : FlatWardVector) :
    middleProjectedGram a b r s =
      g₀ r s-(g₀ b b*g₀ r a*g₀ a s-g₀ a b*(g₀ r a*g₀ b s+g₀ r b*g₀ a s)+
        g₀ a a*g₀ r b*g₀ b s)/middleTangentGram a b := by
  unfold middleProjectedGram middleFirstProjectionCoeff middleSecondProjectionCoeff
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul,
    div_eq_mul_inv]
  rw [middle_metric_symm a r,middle_metric_symm b r]
  ring

theorem middle_projected_gram_symm (a b r s : FlatWardVector) :
    middleProjectedGram a b r s=middleProjectedGram a b s r := by
  rw [middle_projected_gram_formula,middle_projected_gram_formula,
    middle_metric_symm r s,middle_metric_symm r a,middle_metric_symm r b,
    middle_metric_symm s a,middle_metric_symm s b]
  simp only [div_eq_mul_inv]
  ring

private theorem middle_projected_kills_first (a b r : FlatWardVector)
    (D : middleTangentGram a b≠0) : middleProjectedGram a b a r=0 := by
  rw [middle_projected_gram_formula]
  field_simp [D]
  unfold middleTangentGram
  ring

private theorem middle_projected_kills_second (a b r : FlatWardVector)
    (D : middleTangentGram a b≠0) : middleProjectedGram a b b r=0 := by
  rw [middle_projected_gram_formula,middle_metric_symm b a]
  field_simp [D]
  unfold middleTangentGram
  ring

def middleFrameCoeffs (a b x y r : FlatWardVector) : Fin 4→ℝ :=
  (middleAmbientFrame a b x y)⁻¹ *ᵥ middleAmbientCoord r

private theorem middle_frame_mul_readback (a b x y r : FlatWardVector)
    (N : (middleAmbientFrame a b x y).det≠0) :
    (middleAmbientFrame a b x y) *ᵥ middleFrameCoeffs a b x y r=middleAmbientCoord r := by
  rw [middleFrameCoeffs,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr N),
    Matrix.one_mulVec]

theorem middle_frame_decomposition (a b x y r : FlatWardVector)
    (N : (middleAmbientFrame a b x y).det≠0) :
    let c := middleFrameCoeffs a b x y r
    r=c 0•a+c 1•b+c 2•x+c 3•y := by
  let c := middleFrameCoeffs a b x y r
  change r=c 0•a+c 1•b+c 2•x+c 3•y
  have H := middle_frame_mul_readback a b x y r N
  have E (i : Fin 4) := congrFun H i
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,middleAmbientFrame,middleAmbientCoord,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_comm,mul_left_comm,add_assoc] using (E 0).symm
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,middleAmbientFrame,middleAmbientCoord,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_comm,mul_left_comm,add_assoc] using (E 1).symm
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,middleAmbientFrame,middleAmbientCoord,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_comm,mul_left_comm,add_assoc] using (E 2).symm
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_four,middleAmbientFrame,middleAmbientCoord,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_comm,mul_left_comm,add_assoc] using (E 3).symm

private def middleBlock (c d : Fin 4→ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (![![1,0,0,0],![0,1,0,0],c,d] j) i

private theorem middle_block_det (c d : Fin 4→ℝ) :
    (middleBlock c d).det=c 2*d 3-c 3*d 2 := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [middleBlock,Fin.succAbove,Fin.castSucc]
  ring

theorem middle_frame_det_factor (a b x y r s : FlatWardVector)
    (N : (middleAmbientFrame a b x y).det≠0) :
    let c := middleFrameCoeffs a b x y r
    let d := middleFrameCoeffs a b x y s
    (middleAmbientFrame a b r s).det=(middleAmbientFrame a b x y).det*(c 2*d 3-c 3*d 2) := by
  let M := middleAmbientFrame a b x y
  let c := middleFrameCoeffs a b x y r
  let d := middleFrameCoeffs a b x y s
  have E : M*middleBlock c d=middleAmbientFrame a b r s := by
    ext i j
    fin_cases j
    · simp [M,middleAmbientFrame,middleBlock,Matrix.mul_apply,Fin.sum_univ_four]
    · simp [M,middleAmbientFrame,middleBlock,Matrix.mul_apply,Fin.sum_univ_four]
    · simpa [M,middleBlock,middleAmbientFrame,Matrix.mul_apply,Matrix.mulVec,dotProduct]
        using congrFun (middle_frame_mul_readback a b x y r N) i
    · simpa [M,middleBlock,middleAmbientFrame,Matrix.mul_apply,Matrix.mulVec,dotProduct]
        using congrFun (middle_frame_mul_readback a b x y s N) i
  change (middleAmbientFrame a b r s).det=M.det*(c 2*d 3-c 3*d 2)
  rw [← E,Matrix.det_mul,middle_block_det]

def middleProjectedGap (a b x y : FlatWardVector) : ℝ :=
  (middleProjectedGram a b x y)^2-middleProjectedGram a b x x*middleProjectedGram a b y y

def middleNormalCoords (a b x y r : FlatWardVector) : ℝ×ℝ :=
  let U := √(middleProjectedGram a b x x)
  let G := middleProjectedGram a b x y
  let D := √(middleProjectedGap a b x y)
  let c := middleFrameCoeffs a b x y r
  (c 3*D/U,c 2*U+c 3*G/U)

private theorem middle_projected_expansion (a b x y r s : FlatWardVector)
    (N : (middleAmbientFrame a b x y).det≠0) (T : middleTangentGram a b≠0) :
    let P := middleProjectedGram a b
    let c := middleFrameCoeffs a b x y r
    let d := middleFrameCoeffs a b x y s
    P r s=c 2*d 2*P x x+(c 2*d 3+c 3*d 2)*P x y+c 3*d 3*P y y := by
  let P := middleProjectedGram a b
  let c := middleFrameCoeffs a b x y r
  let d := middleFrameCoeffs a b x y s
  have R : r=c 0•a+c 1•b+c 2•x+c 3•y := middle_frame_decomposition a b x y r N
  have S : s=d 0•a+d 1•b+d 2•x+d 3•y := middle_frame_decomposition a b x y s N
  have A (z : FlatWardVector) : P a z=0 := middle_projected_kills_first a b z T
  have B (z : FlatWardVector) : P b z=0 := middle_projected_kills_second a b z T
  have A' (z : FlatWardVector) : P z a=0 := (middle_projected_gram_symm a b z a).trans (A _)
  have B' (z : FlatWardVector) : P z b=0 := (middle_projected_gram_symm a b z b).trans (B _)
  have E : P y x=P x y := middle_projected_gram_symm a b y x
  change P r s=c 2*d 2*P x x+(c 2*d 3+c 3*d 2)*P x y+c 3*d 3*P y y
  conv_lhs => rw [R,S]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,A,B,A',B',
    mul_zero,zero_add,add_zero,E]
  ring

theorem middle_normal_coords_metric (a b x y r s : FlatWardVector)
    (N : (middleAmbientFrame a b x y).det≠0) (T : middleTangentGram a b≠0)
    (X : 0<middleProjectedGram a b x x) (D : 0<middleProjectedGap a b x y) :
    lorentzDot (middleNormalCoords a b x y r) (middleNormalCoords a b x y s)=middleProjectedGram a b r s := by
  let P := middleProjectedGram a b
  let U := √(P x x)
  let G := P x y
  let V := P y y
  let B := √(middleProjectedGap a b x y)
  let c := middleFrameCoeffs a b x y r
  let d := middleFrameCoeffs a b x y s
  have X0 : 0<U := Real.sqrt_pos.2 X
  have U2 : U^2=P x x := Real.sq_sqrt X.le
  have B2 : B^2=G^2-P x x*V := Real.sq_sqrt D.le
  change -(c 3*B/U)*(d 3*B/U)+(c 2*U+c 3*G/U)*(d 2*U+d 3*G/U)=P r s
  rw [middle_projected_expansion a b x y r s N T]
  change _=c 2*d 2*P x x+(c 2*d 3+c 3*d 2)*G+c 3*d 3*V
  rw [← U2] at B2 ⊢
  field_simp [X0.ne']
  linear_combination -(c 3*d 3)*B2

theorem middle_normal_coords_oriented_det (a b x y r s : FlatWardVector)
    (N : (middleAmbientFrame a b x y).det≠0) (X : 0<middleProjectedGram a b x x) :
    orientedDet (middleNormalCoords a b x y r) (middleNormalCoords a b x y s)*
      (middleAmbientFrame a b x y).det =
      -(√(middleProjectedGap a b x y))*(middleAmbientFrame a b r s).det := by
  let U := √(middleProjectedGram a b x x)
  let G := middleProjectedGram a b x y
  let B := √(middleProjectedGap a b x y)
  let c := middleFrameCoeffs a b x y r
  let d := middleFrameCoeffs a b x y s
  let K := (middleAmbientFrame a b x y).det
  rw [middle_frame_det_factor a b x y r s N]
  change ((c 3*B/U)*(d 2*U+d 3*G/U)-(c 2*U+c 3*G/U)*(d 3*B/U))*K= -B*(K*(c 2*d 3-c 3*d 2))
  field_simp [show U≠0 from (Real.sqrt_pos.2 X).ne']
  ring

#print axioms middle_projected_gram_formula
#print axioms middle_frame_det_factor
#print axioms middle_normal_coords_metric
#print axioms middle_normal_coords_oriented_det
end
end SAQG.Causal.FacetTransport
