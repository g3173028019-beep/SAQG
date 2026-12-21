import Dynamics.Section16SecondTraceRule

/-! The actual degenerate-eigenspace projector and the grouped loaded
weights mentioned in SAQG §16 lines 4668–4669. Repeated eigenvectors
are never regarded as independently propagated channels. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open scoped Matrix Matrix.Norms.L2Operator Topology
open Filter Set Matrix MeasureTheory SAQG.Quantum
namespace SAQG.Full.Dynamics.Section16SecondTrace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

noncomputable def trueSpectralProjector (A : M) (a : ℝ) : M := by
  classical
  exact cfc (fun x : ℝ => if x=a then 1 else 0) A

theorem trueSpectralProjector_frame {A : M} (hA : A.IsHermitian) (a : ℝ) :
    trueSpectralProjector A a=
      trueFrame hA*diagonal (fun i => if hA.eigenvalues i=a then 1 else 0)*(trueFrame hA)ᵀ := by
  classical
  exact cfc_frame hA (fun x => if x=a then 1 else 0)

theorem trueSpectralProjector_orthogonal {A : M} (hA : A.IsHermitian) (a : ℝ) :
    (trueSpectralProjector A a)ᵀ=trueSpectralProjector A a ∧
    trueSpectralProjector A a*trueSpectralProjector A a=trueSpectralProjector A a := by
  classical
  let U := trueFrame hA
  let D : M := diagonal (fun i => if hA.eigenvalues i=a then 1 else 0)
  have hQ : trueSpectralProjector A a=U*D*Uᵀ := trueSpectralProjector_frame hA a
  have hD : Dᵀ=D := Matrix.diagonal_transpose _
  have hD₂ : D*D=D := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : hA.eigenvalues i=a <;> simp [hi]
  rw [hQ]
  refine ⟨by rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hD,
    Matrix.mul_assoc],?_⟩
  calc
    _ = U*(D*(Uᵀ*U)*D)*Uᵀ := by noncomm_ring
    _ = _ := by rw [trueFrame_left hA,mul_one,hD₂]

theorem trueSpectralProjector_range {A : M} (hA : A.IsHermitian) (a : ℝ) (x : ι → ℝ) :
    trueSpectralProjector A a *ᵥ x=x ↔ A *ᵥ x=a • x := by
  classical
  let U := trueFrame hA
  let E : M := diagonal hA.eigenvalues
  let D : M := diagonal (fun i => if hA.eigenvalues i=a then 1 else 0)
  have hQ : trueSpectralProjector A a=U*D*Uᵀ := trueSpectralProjector_frame hA a
  have hU₁ : Uᵀ*U=1 := trueFrame_left hA
  have hU₂ : U*Uᵀ=1 := trueFrame_right hA
  have hA' : A=U*E*Uᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id] at h
    change A=U*E*star U at h
    rwa [transpose_star_real]
  have hED : E*D=a • D := by
    unfold E D
    rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_smul]
    congr 1
    funext i
    by_cases hi : hA.eigenvalues i=a <;> simp [hi]
  have hAQ : A*trueSpectralProjector A a=a • trueSpectralProjector A a := by
    rw [hQ,hA']
    calc
      _ = U*(E*(Uᵀ*U)*D)*Uᵀ := by noncomm_ring
      _ = _ := by rw [hU₁,mul_one,hED,Matrix.mul_smul,Matrix.smul_mul]
  constructor
  · intro hx
    calc
      A *ᵥ x = A *ᵥ (trueSpectralProjector A a *ᵥ x) := by rw [hx]
      _ = (A*trueSpectralProjector A a) *ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = a • x := by rw [hAQ,Matrix.smul_mulVec,hx]
  · intro hx
    let w := Uᵀ *ᵥ x
    have hUE : Uᵀ*A=E*Uᵀ := by
      rw [hA']
      calc
        _ = (Uᵀ*U)*E*Uᵀ := by noncomm_ring
        _ = _ := by rw [hU₁,one_mul]
    have hw : E *ᵥ w=a • w := by
      unfold w
      rw [Matrix.mulVec_mulVec,←hUE,←Matrix.mulVec_mulVec,hx,Matrix.mulVec_smul]
    have hDw : D *ᵥ w=w := by
      funext i
      have hi := congrFun hw i
      have hwi : hA.eigenvalues i*w i=a*w i := by
        exact (Matrix.mulVec_diagonal hA.eigenvalues w i).symm.trans hi
      unfold D
      rw [Matrix.mulVec_diagonal]
      by_cases hgap : hA.eigenvalues i=a
      · simp [hgap]
      · have hz : (hA.eigenvalues i-a)*w i=0 := by rw [sub_mul,hwi,sub_self]
        have hzero : w i=0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hgap)
        simp [hgap,hzero]
    rw [hQ,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hDw]
    unfold w
    rw [Matrix.mulVec_mulVec,hU₂,Matrix.one_mulVec]

noncomputable def groupedLoadedWeight (S : SpectralPort ι) (c a : ℝ) : ℝ :=
  trace (vecMulVec (spectralColumn S) (spectralColumn S)*trueSpectralProjector (loadedSquaredMass S c) a)

theorem groupedLoadedWeight_eq_fiber (S : SpectralPort ι) (c a : ℝ) (hc : 0≤c) :
    groupedLoadedWeight S c a =
      ∑ i∈Finset.univ.filter (fun i => (loadedPort S c hc).mass i=a), (loadedPort S c hc).p i := by
  classical
  let v := spectralColumn S
  let P := loadedPort S c hc
  let hA := (loaded_posDef S c hc).isHermitian
  let U := trueFrame hA
  let w := Uᵀ *ᵥ v
  change trace (vecMulVec v v*trueSpectralProjector _ a)=_
  rw [trueSpectralProjector_frame hA a,trace_left_frame,rank_one_in_frame]
  simp only [trace,diag,Matrix.mul_diagonal,Matrix.vecMulVec_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change w i*w i*(if P.mass i=a then 1 else 0)=if P.mass i=a then (w i)^2 else 0
  by_cases hi : P.mass i=a <;> simp [hi,pow_two]

private theorem sum_by_loaded_eigenvalue (d q : ι → ℝ) (k : ℝ → ℝ) :
    (∑ b∈Finset.univ.image d, (∑ i∈Finset.univ.filter (fun i => d i=b), q i)*k b)=
      ∑ i, q i*k (d i) := by
  classical
  calc
    _ = ∑ b∈Finset.univ.image d, ∑ i∈Finset.univ.filter (fun i => d i=b), q i*k (d i) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩) _

theorem loaded_grouped_pair_reading (S : SpectralPort ι) (c : ℝ) (hc : 0≤c)
    (K : ℝ → ℝ → ℝ) :
    let P := loadedPort S c hc
    let F := Finset.univ.image P.mass
    (∑ a∈F, ∑ b∈F, groupedLoadedWeight S c a*groupedLoadedWeight S c b*K a b)=
      ∑ i, ∑ j, P.p i*P.p j*K (P.mass i) (P.mass j) := by
  classical
  dsimp only
  simp_rw [groupedLoadedWeight_eq_fiber S c _ hc]
  let d := (loadedPort S c hc).mass
  let q := (loadedPort S c hc).p
  let F := Finset.univ.image d
  let Q (b : ℝ) := ∑ i∈Finset.univ.filter (fun i => d i=b), q i
  change (∑ a∈F, ∑ b∈F, Q a*Q b*K a b)=∑ i, ∑ j, q i*q j*K (d i) (d j)
  calc
    _ = ∑ a∈F, Q a*(∑ b∈F, Q b*K a b) := by simp only [Finset.mul_sum,mul_assoc]
    _ = ∑ a∈F, Q a*(∑ j, q j*K a (d j)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show (∑ b∈F,Q b*K a b)=∑ j,q j*K a (d j) from sum_by_loaded_eigenvalue d q (K a)]
    _ = ∑ i, q i*(∑ j, q j*K (d i) (d j)) := sum_by_loaded_eigenvalue d q _
    _ = _ := by simp only [Finset.mul_sum,mul_assoc]

/-- The smooth source identity written using one true projector weight
per distinct loaded eigenvalue. -/
theorem loadedFunctionalTrace_second_grouped (S : SpectralPort ι)
    (φ φ₁ φ₂ : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (φ₁ x) x)
    (hφ₁ : ∀ x, HasDerivAt φ₁ (φ₂ x) x) (hφ₂ : Continuous φ₂)
    (c : ℝ) (hc : 0≤c) :
    let F := Finset.univ.image (loadedPort S c hc).mass
    HasDerivAt (fun d : ℝ => deriv (loadedFunctionalTrace S φ) d)
      (∑ a∈F, ∑ b∈F, groupedLoadedWeight S c a*groupedLoadedWeight S c b*
        ∫ θ in (0:ℝ)..1, φ₂ ((1-θ)*a+θ*b)) c := by
  classical
  dsimp only
  have hQ := loaded_grouped_pair_reading S c hc
    (fun a b => ∫ θ in (0:ℝ)..1, φ₂ ((1-θ)*a+θ*b))
  dsimp only at hQ
  rw [hQ]
  exact loadedFunctionalTrace_second_hasDerivAt S φ φ₁ φ₂ hφ hφ₁ hφ₂ c hc

#print axioms trueSpectralProjector_orthogonal
#print axioms trueSpectralProjector_range
#print axioms groupedLoadedWeight_eq_fiber
#print axioms loaded_grouped_pair_reading
#print axioms loadedFunctionalTrace_second_grouped
end SAQG.Full.Dynamics.Section16SecondTrace
