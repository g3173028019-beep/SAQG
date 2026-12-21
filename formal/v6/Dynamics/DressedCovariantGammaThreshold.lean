import Dynamics.DressedCovariantGammaResponse

/-! Applied static stiffness, inertia loss, and the two-sided spacelike
crossing for the actual frozen/live matter-plus-mount gamma graph. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Filter Set Topology SAQG.Quantum DressedMountFock
set_option maxHeartbeats 1250000

def covariantMeasuredAmplitudeKernel {L : Type*} [Fintype L]
    (E : L→ℝ) (g : L→ℂ) (z : ℝ) : ℝ :=
  z*covariantMeasuredAmplitudeQuotient E g z

theorem covariant_measured_quotient_continuous_zero {L : Type*} [Fintype L]
    (E : L→ℝ) (g : L→ℂ) (hE : ∀ j,0<E j) :
    ContinuousAt (covariantMeasuredAmplitudeQuotient E g) 0 := by
  let f := fun (j : L) (z : ℝ) => ‖g j‖^2/(E j*(E j^2+z))
  have h₁ (j : L) : ContinuousAt (f j) 0 := by
    unfold f
    apply continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
    change E j*(E j^2+0) ≠ 0
    rw [add_zero]
    exact mul_ne_zero (hE j).ne' (pow_ne_zero 2 (hE j).ne')
  have hsum : ContinuousAt (fun z => ∑ j,f j z) 0 :=
    tendsto_finsetSum Finset.univ fun j _ => (h₁ j).tendsto
  exact continuousAt_const.mul hsum

theorem covariant_measured_kernel_derivative_zero {L : Type*} [Fintype L]
    (E : L→ℝ) (g : L→ℂ) (hE : ∀ j,0<E j) :
    HasDerivAt (covariantMeasuredAmplitudeKernel E g) (covariantMeasuredAmplitudeQuotient E g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
  refine ((covariant_measured_quotient_continuous_zero E g hE).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z≠0 := hz
  simp only [covariantMeasuredAmplitudeKernel,zero_mul,sub_zero]
  field_simp [hne]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "K" => (κ×(ι×Copy))
local notation "Site" => (K⊕K)

theorem actual_covariant_graph_static_and_inertia_loss (S : SpectralPort ι)
    (x a b I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (π : κ≃κ) (hπ : ∀ t,k (π t)= -k t) :
    let d := actualCovariantGammaGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let w := actualCovariantGammaWeight S x a b I Ω k ord
    let E := fun p => d p+e p
    let G := actualCovariantLiveCoefficient S x a b I Ω E₀ k ord
    let F := actualCovariantFrozenCoefficient S x a b I Ω k ord
    let Kfull := covariantMeasuredAmplitudeKernel E G
    let Kfrozen := covariantMeasuredAmplitudeKernel d F
    Kfull 0=0 ∧ Kfrozen 0=0 ∧
      HasDerivAt Kfull (DressedCovariance.quotient E w 0) 0 ∧
      HasDerivAt Kfrozen (DressedCovariance.quotient d w 0) 0 ∧
      deriv Kfrozen 0-deriv Kfull 0=2*∑ p,w p*e p/(d p*(d p+e p)) := by
  intro d e w E G F Kfull Kfrozen
  have hd (p : ActualMountSidebandLabel κ ι) : 0<d p :=
    actual_covariant_pair_gap_positive S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2
  have he (p : ActualMountSidebandLabel κ ι) : 0≤e p :=
    mul_nonneg (Nat.cast_nonneg _) hΩ.le
  have hE (p : ActualMountSidebandLabel κ ι) : 0<E p :=
    add_pos_of_pos_of_nonneg (hd p) (he p)
  have hR := actual_covariant_graph_response_comparison S x a b I Ω E₀ hI hΩ k ord π hπ 0 (by norm_num)
  have hLQ : covariantMeasuredAmplitudeQuotient E G 0=DressedCovariance.quotient E w 0 := hR.1
  have hFQ : covariantMeasuredAmplitudeQuotient d F 0=DressedCovariance.quotient d w 0 := hR.2.1
  have hL := covariant_measured_kernel_derivative_zero E G hE
  have hF := covariant_measured_kernel_derivative_zero d F hd
  rw [hLQ] at hL
  rw [hFQ] at hF
  refine ⟨?_,?_,hL,hF,?_⟩
  · simp [Kfull,covariantMeasuredAmplitudeKernel]
  · simp [Kfrozen,covariantMeasuredAmplitudeKernel]
  · change deriv (covariantMeasuredAmplitudeKernel d F) 0-
      deriv (covariantMeasuredAmplitudeKernel E G) 0=_
    rw [hL.deriv,hF.deriv]
    exact DressedCovariance.exact_covariant_static_inertia_loss d e w hd he

theorem actual_covariant_graph_spacelike_two_sides (S : SpectralPort ι)
    (x a b I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (π : κ≃κ) (hπ : ∀ t,k (π t)= -k t)
    (active : ∃ p : ActualMountSidebandLabel κ ι,
      0 < actualMountVacuumSidebandEnergy Ω p ∧ 0 < actualCovariantGammaWeight S x a b I Ω k ord p) :
    let d := actualCovariantGammaGap S x a b k
    let e := actualMountVacuumSidebandEnergy (κ:=κ) (ι:=ι) Ω
    let Kfull := covariantMeasuredAmplitudeKernel (fun p => d p+e p)
      (actualCovariantLiveCoefficient S x a b I Ω E₀ k ord)
    let Kfrozen := covariantMeasuredAmplitudeKernel d
      (actualCovariantFrozenCoefficient S x a b I Ω k ord)
    ∃ a₀ b₀ : ℝ, 0<a₀ ∧ 0<b₀ ∧
      (∀ z, 0<z → z<a₀ → Kfull z<Kfrozen z) ∧
      (∀ z, b₀<z → Kfrozen z<Kfull z) := by
  intro d e Kfull Kfrozen
  let E := fun p => d p+e p
  let w := actualCovariantGammaWeight S x a b I Ω k ord
  have hd (p : ActualMountSidebandLabel κ ι) : 0<d p :=
    actual_covariant_pair_gap_positive S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2
  have he (p : ActualMountSidebandLabel κ ι) : 0≤e p :=
    mul_nonneg (Nat.cast_nonneg _) hΩ.le
  have hw (p : ActualMountSidebandLabel κ ι) : 0≤w p := sq_nonneg _
  obtain ⟨a₀,b₀,ha₀,hb₀,hleft,hright⟩ := DressedCovariance.finite_active_assembly_two_sides d e w hd he hw active
  have heq (z : ℝ) (hz : 0≤z) :
      Kfull z=z*DressedCovariance.quotient E w z ∧
        Kfrozen z=z*DressedCovariance.quotient d w z := by
    have H := actual_covariant_graph_response_comparison S x a b I Ω E₀ hI hΩ k ord π hπ z hz
    exact ⟨congrArg ((z:ℝ)*·) H.1,congrArg ((z:ℝ)*·) H.2.1⟩
  refine ⟨a₀,b₀,ha₀,hb₀,?_ ,?_⟩
  · intro z hz hl
    obtain ⟨hx,hy⟩ := heq z hz.le
    rw [hx,hy]
    exact mul_lt_mul_of_pos_left (hleft z hz hl) hz
  · intro z hz
    have hz₀ := hb₀.trans hz
    obtain ⟨hx,hy⟩ := heq z hz₀.le
    rw [hx,hy]
    exact mul_lt_mul_of_pos_left (hright z hz) hz₀

#print axioms covariant_measured_kernel_derivative_zero
#print axioms actual_covariant_graph_static_and_inertia_loss
#print axioms actual_covariant_graph_spacelike_two_sides
end SAQG.Full.Dynamics
