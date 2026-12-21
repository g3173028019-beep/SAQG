import Dynamics.DressedMotionBerryOrigin
import Dynamics.DressedMotionJointLoss

/-! §18.08, line 5403: exact quadratic isolation estimate on the true
frequencies of the bare support. The positive signed block equation permits
elimination of the negative block. No smooth choice of eigenbasis,
nondegeneracy, opening of a rejection band, or fitted pole list is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
namespace SAQG.Full.Dynamics
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem positive_body_second_order
    (S : SpectralPort ι) (r μ g : ℝ) (hg : 0<g) (hm : ∀ i, g≤S.mass i)
    (hμ : 0<μ) (v : SignedBlockIndex ι→ℝ) (hv : v≠0)
    (he : realSignedScalarBody S r *ᵥ v=μ • v) :
    ∃ j, |μ-S.mass j|≤r^2*(∑ i, |S.column i|)/g := by
  have hY (i : ι) := actual_dressed_positive_eigenvector_lower_row S r μ hμ v he i
  have hX : ∃ j, v (j,0)≠0 := by
    by_contra! hh
    apply hv
    have hL : signedFirstLeft S v=0 := by simp [signedFirstLeft,hh]
    funext ⟨i,k⟩
    fin_cases k
    · exact hh i
    · change v (i,1)=0
      rw [hY,hL,mul_zero,zero_div]
  obtain ⟨k,hk⟩ := hX
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i : ι => |v (i,0)|) ⟨k,Finset.mem_univ k⟩
  have hj₀ : 0 < |v (j,0)| :=
    lt_of_lt_of_le (abs_pos.mpr hk) (hj k (Finset.mem_univ k))
  let L := ∑ i, |S.column i|
  let K := ∑ i, (S.column i)^2/(S.mass i+μ)
  have hK0 : 0≤K := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (add_pos (S.positive i) hμ).le
  have hK1 : K≤1/g := by
    calc
      K ≤ ∑ i, (S.column i)^2/g := by
        apply Finset.sum_le_sum
        intro i _
        exact div_le_div_of_nonneg_left (sq_nonneg _) hg (by linarith [hm i])
      _ = 1/g := by rw [←Finset.sum_div,S.unit]
  have hL (i : ι) : |S.column i|≤1 := by
    have hi : S.column i ^2≤1 := by
      rw [←S.unit]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (S.column k)) (Finset.mem_univ i)
    nlinarith [sq_abs (S.column i),abs_nonneg (S.column i)]
  have hVec : abs (signedFirstLeft S v) ≤ L * abs (v (j,0)) := by
    calc
      _ ≤ ∑ i, |S.column i*v (i,0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, abs (S.column i) * abs (v (j,0)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ i)) (abs_nonneg _)
      _ = _ := by unfold L; rw [Finset.sum_mul]
  have hR : signedFirstRight S v=r*signedFirstLeft S v*K := by
    unfold signedFirstRight K
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hY]; ring
  have hEq := congrFun he (j,0)
  rw [actual_signed_body_mulVec_left,hR] at hEq
  change S.mass j*v (j,0)+r*S.column j*(r*signedFirstLeft S v*K)=μ*v (j,0) at hEq
  have hres : (μ-S.mass j)*v (j,0)=r^2*S.column j*signedFirstLeft S v*K := by
    linear_combination -hEq
  have hLp : 0≤L := Finset.sum_nonneg fun i _ => abs_nonneg (S.column i)
  have hh : abs (μ-S.mass j) * abs (v (j,0))≤(r^2*L/g) * abs (v (j,0)) := by
    rw [←abs_mul,hres,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r),abs_of_nonneg hK0]
    calc
      _ ≤ r^2*1*(L * abs (v (j,0)))*(1/g) := by
        refine mul_le_mul ?_ hK1 hK0 (by positivity)
        refine mul_le_mul ?_ hVec (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (hL j) (sq_nonneg r)
      _ = _ := by ring
  exact ⟨j,le_of_mul_le_mul_right hh hj₀⟩

/-- The actual scalar eigenvalues, including repeat/inactive eigenlevels. -/
theorem actual_signed_body_isolated_mass_quadratic (S : SpectralPort ι)
    (r g : ℝ) (hg : 0<g) (hm : ∀ i, g≤S.mass i) (k : SignedBlockIndex ι) :
    ∃ j, |(|dressedSignedEigen S r k|)-S.mass j|≤r^2*(∑ i, |S.column i|)/g := by
  let H := actual_real_signed_body_is_hermitian S r
  let μ := dressedSignedEigen S r k
  let v : SignedBlockIndex ι → ℝ := ⇑(H.eigenvectorBasis k)
  have hv : v≠0 := (WithLp.ofLp_eq_zero 2).ne.2 (H.eigenvectorBasis.orthonormal.ne_zero k)
  have he : realSignedScalarBody S r *ᵥ v=μ • v := H.mulVec_eigenvectorBasis k
  have hμ : μ≠0 := actual_real_signed_body_eigen_ne S r k
  rcases lt_or_gt_of_ne hμ with hn|hp
  · rw [show dressedSignedEigen S r k=μ from rfl,abs_of_neg hn]
    let w := signedPairQuarterTurn v
    have hw : w≠0 := by
      intro hw
      apply hv
      have h := signedPairQuarterTurn_squared v
      change signedPairQuarterTurn w=-v at h
      have hz : signedPairQuarterTurn (0 : SignedBlockIndex ι→ℝ)=0 := by
        funext ⟨i,j⟩
        fin_cases j <;> simp [signedPairQuarterTurn]
      rw [hw,hz] at h
      exact neg_eq_zero.mp h.symm
    have hw' : realSignedScalarBody S r *ᵥ w=(-μ) • w := by
      change realSignedScalarBody S r *ᵥ signedPairQuarterTurn v=(-μ) • signedPairQuarterTurn v
      rw [actual_signed_body_anticommutes_turn,he]
      funext ⟨i,j⟩
      fin_cases j <;> simp [signedPairQuarterTurn,Pi.smul_apply,smul_eq_mul] <;> ring
    exact positive_body_second_order S r (-μ) g hg hm (neg_pos.mpr hn) w hw hw'
  · rw [show dressedSignedEigen S r k=μ from rfl,abs_of_pos hp]
    exact positive_body_second_order S r μ g hg hm hp v hv he

theorem actual_octet_radial_frequencies_quadratic (S : SpectralPort ι)
    (q : MountedSignedCoordinate) (g : ℝ) (hg : 0<g)
    (hm : ∀ i, g≤S.mass i) (k : SignedBlockIndex ι) :
    ∃ j, |(|dressedSignedEigen S (dressedRadialLoad (q 0) (q 1) (q 2)) k|)-S.mass j|
      ≤ ‖q‖^2*(∑ i, |S.column i|)/g := by
  rw [actual_signed_coordinate_norm_sq,←dressedRadialLoad_sq]
  exact actual_signed_body_isolated_mass_quadratic S _ g hg hm k

private def mountedOrthogonalUnit {α : Type} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℝ) (hW : Wᵀ*W=1) : (Matrix α α ℝ)ˣ where
  val := W
  inv := Wᵀ
  val_inv := mul_eq_one_comm.mp hW
  inv_val := hW

theorem actual_octet_magnitude_spectrum_is_radial (S : SpectralPort ι) (q : MountedSignedCoordinate) :
    spectrum ℝ (actualDressedOctetMagnitude S (q 0) (q 1) (q 2)) =
      Set.range (fun k => |dressedSignedEigen S (dressedRadialLoad (q 0) (q 1) (q 2)) k|) := by
  let x := q 0
  let a := q 1
  let b := q 2
  let r := dressedRadialLoad x a b
  let d (k : SignedBlockIndex ι) := |dressedSignedEigen S r k|
  let U := dressedSignedEigenframe S r
  let K := dressedBodyLift x a b U
  let L := dressedBodyLift x a b (diagonal d)
  have hK : Kᵀ*K=1 := by
    change (dressedBodyLift x a b U)ᵀ*dressedBodyLift x a b U=1
    rw [dressedBodyLift_transpose,←dressedBodyLift_mul,dressedSignedEigenframe_left,dressedBodyLift_one]
  have hBody : actualDressedOctetMagnitude S x a b=K*L*Kᵀ := by
    change dressedBodyLift x a b (U*diagonal d*Uᵀ)=K*L*Kᵀ
    rw [dressedBodyLift_mul,dressedBodyLift_mul,←dressedBodyLift_transpose]
  change spectrum ℝ (actualDressedOctetMagnitude S x a b)=Set.range d
  rw [hBody]
  have hB : spectrum ℝ (K*L*Kᵀ)=spectrum ℝ L :=
    spectrum.units_conjugate (u:=mountedOrthogonalUnit K hK)
  rw [hB]
  let W := dressedAmbientGauge (ι:=ι) x a b
  let e := dressedAmbientSplit ι
  let f (p : ι×Copy) := d (e p).1
  have hW : Wᵀ*W=1 := dressed_ambient_gauge_orthogonal x a b
  have hL : L=W*diagonal f*Wᵀ := by
    change W*(dressedFourfold (diagonal d)).submatrix e e*Wᵀ=_
    rw [dressedFourfold_diagonal,Matrix.submatrix_diagonal_equiv] <;> rfl
  rw [hL]
  have hS : spectrum ℝ (W*diagonal f*Wᵀ)=spectrum ℝ (diagonal f) :=
    spectrum.units_conjugate (u:=mountedOrthogonalUnit W hW)
  rw [hS,spectrum_diagonal]
  ext m
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨(e p).1,hp⟩
  · rintro ⟨k,hk⟩
    refine ⟨e.symm (k,0),?_⟩
    simpa only [f,Equiv.apply_symm_apply] using hk

theorem original_actual_isolated_support_mass_changes_quadratically
    (S : SpectralPort ι) (q : MountedSignedCoordinate) (g : ℝ) (hg : 0<g)
    (hm : ∀ i, g≤S.mass i) (m : ℝ)
    (h : m ∈ spectrum ℝ (actualDressedOctetMagnitude S (q 0) (q 1) (q 2))) :
    ∃ j, |m-S.mass j|≤‖q‖^2*(∑ i, |S.column i|)/g := by
  rw [actual_octet_magnitude_spectrum_is_radial] at h
  obtain ⟨k,rfl⟩ := h
  exact actual_octet_radial_frequencies_quadratic S q g hg hm k

theorem original_actual_isolated_support_uniform_second_order (S : SpectralPort ι) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : MountedSignedCoordinate, ∀ m : ℝ,
      m ∈ spectrum ℝ (actualDressedOctetMagnitude S (q 0) (q 1) (q 2)) →
      ∃ j, |m-S.mass j|≤C*‖q‖^2 := by
  letI : Nonempty ι := by
    by_contra hn
    letI : IsEmpty ι := not_nonempty_iff.mp hn
    simpa using S.unit
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ S.mass Finset.univ_nonempty
  let g := S.mass k
  have hg : 0<g := S.positive k
  have hm (i : ι) : g≤S.mass i := hk i (Finset.mem_univ i)
  let A := ∑ i, |S.column i|
  refine ⟨A/g,div_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (S.column i))) hg.le,?_⟩
  intro q m hm'
  obtain ⟨j,hj⟩ := original_actual_isolated_support_mass_changes_quadratically S q g hg hm m hm'
  refine ⟨j,hj.trans_eq ?_⟩
  change ‖q‖^2*A/g=A/g*‖q‖^2
  ring

#print axioms original_actual_isolated_support_uniform_second_order
#print axioms actual_octet_magnitude_spectrum_is_radial
#print axioms original_actual_isolated_support_mass_changes_quadratically
#print axioms actual_signed_body_isolated_mass_quadratic
#print axioms actual_octet_radial_frequencies_quadratic
end SAQG.Full.Dynamics
