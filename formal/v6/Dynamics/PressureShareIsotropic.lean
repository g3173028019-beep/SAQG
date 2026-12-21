import Dynamics.PressureDirection
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Actual rotationally invariant directions in the normalized five
traceless strains. No isotropic moment is given as an assumption:
the four elementary proper rotations suffice to derive it. -/
noncomputable section
namespace SAQG.Full.Dynamics.PressureShare
open MeasureTheory Set Matrix PressureLineMoments
open scoped Matrix
set_option maxHeartbeats 1550000

abbrev Direction := Fin 3→ℝ
def directionStrain (n : Direction) : Fin 5→ℝ := strainRay (n 0) (n 1) (n 2)

def directionCycle (n : Direction) : Direction := ![n 1,n 2,n 0]
def directionHalfX (n : Direction) : Direction := ![n 0,-n 1,-n 2]
def directionHalfY (n : Direction) : Direction := ![-n 0,n 1,-n 2]
def directionEighthZ (n : Direction) : Direction :=
  ![(n 0+n 1)/Real.sqrt 2,(n 1-n 0)/Real.sqrt 2,n 2]

/-- Only these four proper rotations are used from physical isotropy.
The recorded equalities are pushforwards of the physical direction law,
not supplied moments of the answer. -/
structure IsotropicPressureDirections (μ : Measure Direction) : Prop where
  onSphere : ∀ᵐ n ∂μ,n 0 ^ 2+n 1 ^ 2+n 2 ^ 2 = 1
  cycle : Measure.map directionCycle μ=μ
  halfX : Measure.map directionHalfX μ=μ
  halfY : Measure.map directionHalfY μ=μ
  eighthZ : Measure.map directionEighthZ μ=μ

private theorem dirStrain_continuous (i : Fin 5) : Continuous (fun n => directionStrain n i) := by
  fin_cases i <;> simp only [directionStrain,strainRay,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Matrix.cons_val_fin_one] <;> fun_prop

private theorem cycle_continuous : Continuous directionCycle := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [directionCycle,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one] <;> fun_prop

private theorem halfX_continuous : Continuous directionHalfX := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [directionHalfX,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one] <;> fun_prop

private theorem halfY_continuous : Continuous directionHalfY := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [directionHalfY,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one] <;> fun_prop

private theorem eighth_continuous : Continuous directionEighthZ := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [directionEighthZ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one] <;> fun_prop

private theorem direction_cont_integrable (μ : Measure Direction) [IsFiniteMeasure μ]
    (h : IsotropicPressureDirections μ) (f : Direction→ℝ) (hf : Continuous f) :
    Integrable f μ := by
  let S : Set Direction := {n | n 0 ^ 2+n 1 ^ 2+n 2 ^ 2 = 1}
  have hS : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hK : IsCompact S := by
    apply (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a:=(-1:ℝ)) (b:=1))).of_isClosed_subset hS
    intro n hn i _
    have hn' : n 0 ^ 2+n 1 ^ 2+n 2 ^ 2 = 1 := hn
    fin_cases i
    · change n 0 ∈ Icc (-1:ℝ) 1
      exact ⟨by nlinarith [sq_nonneg (n 1),sq_nonneg (n 2)],by nlinarith [sq_nonneg (n 1),sq_nonneg (n 2)]⟩
    · change n 1 ∈ Icc (-1:ℝ) 1
      exact ⟨by nlinarith [sq_nonneg (n 0),sq_nonneg (n 2)],by nlinarith [sq_nonneg (n 0),sq_nonneg (n 2)]⟩
    · change n 2 ∈ Icc (-1:ℝ) 1
      exact ⟨by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)],by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]⟩
  rw [← Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ n ∂μ,n∈S from h.onSphere)]
  exact hf.continuousOn.integrableOn_compact hK

private theorem direction_average_invariant (μ : Measure Direction) (R : Direction→Direction)
    (hR : Continuous R) (he : Measure.map R μ=μ) (f : Direction→ℝ) (hf : Continuous f) :
    (∫ n,f (R n) ∂μ) = ∫ n,f n ∂μ := by
  calc
    _ = ∫ n,f n ∂Measure.map R μ :=
      (integral_map hR.measurable.aemeasurable hf.measurable.aestronglyMeasurable).symm
    _ = _ := by rw [he]

private theorem direction_integral_add {μ : Measure Direction} {f g : Direction→ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ n,f n+g n ∂μ)=(∫ n,f n ∂μ)+(∫ n,g n ∂μ) := integral_add hf hg

private theorem direction_integral_sub {μ : Measure Direction} {f g : Direction→ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ n,f n-g n ∂μ)=(∫ n,f n ∂μ)-(∫ n,g n ∂μ) := integral_sub hf hg

theorem isotropic_actual_fourth_moments (μ : Measure Direction) [IsProbabilityMeasure μ]
    (h : IsotropicPressureDirections μ) :
    (∫ n,n 0^4 ∂μ)=1/5 ∧ (∫ n,n 1^4 ∂μ)=1/5 ∧ (∫ n,n 2^4 ∂μ)=1/5 ∧
    (∫ n,n 0^2*n 1^2 ∂μ)=1/15 ∧ (∫ n,n 1^2*n 2^2 ∂μ)=1/15 ∧
    (∫ n,n 0^2*n 2^2 ∂μ)=1/15 := by
  have hA₁ : (∫ n,n 1^4 ∂μ)=(∫ n,n 0^4 ∂μ) := by
    simpa [directionCycle] using direction_average_invariant μ _ cycle_continuous h.cycle (fun n => n 0^4) (by fun_prop)
  have hA₂ : (∫ n,n 2^4 ∂μ)=(∫ n,n 1^4 ∂μ) := by
    simpa [directionCycle] using direction_average_invariant μ _ cycle_continuous h.cycle (fun n => n 1^4) (by fun_prop)
  have hB₁ : (∫ n,n 1^2*n 2^2 ∂μ)=(∫ n,n 0^2*n 1^2 ∂μ) := by
    simpa [directionCycle] using direction_average_invariant μ _ cycle_continuous h.cycle
      (fun n => n 0^2*n 1^2) (by fun_prop)
  have hB₂ : (∫ n,n 0^2*n 2^2 ∂μ)=(∫ n,n 1^2*n 2^2 ∂μ) := by
    calc
      _ = ∫ n,(directionCycle n) 1^2*(directionCycle n) 2^2 ∂μ := by
        apply integral_congr_ae (Filter.Eventually.of_forall _)
        intro n
        change n 0^2*n 2^2=n 2^2*n 0^2
        ring
      _ = _ := direction_average_invariant μ _ cycle_continuous h.cycle
        (fun n => n 1^2*n 2^2) (by fun_prop)
  have hX := direction_cont_integrable μ h (fun n => n 0^4) (by fun_prop)
  have hY := direction_cont_integrable μ h (fun n => n 1^4) (by fun_prop)
  have hZ := direction_cont_integrable μ h (fun n => n 2^4) (by fun_prop)
  have hXY := direction_cont_integrable μ h (fun n => n 0^2*n 1^2) (by fun_prop)
  have hYZ := direction_cont_integrable μ h (fun n => n 1^2*n 2^2) (by fun_prop)
  have hXZ := direction_cont_integrable μ h (fun n => n 0^2*n 2^2) (by fun_prop)
  have hEighth (n : Direction) :
      (directionEighthZ n) 0^4+(directionEighthZ n) 1^4 =
        (1/2:ℝ)*(n 0^4+n 1^4+6*(n 0^2*n 1^2)) := by
    change ((n 0+n 1)/Real.sqrt 2)^4+((n 1-n 0)/Real.sqrt 2)^4=_
    have hS := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have h4 : Real.sqrt (2:ℝ)^4=4 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,hS]; norm_num
    have r : 0<Real.sqrt (2:ℝ) := by positivity
    rw [div_pow,div_pow,h4]
    ring
  have hE := direction_average_invariant μ _ eighth_continuous h.eighthZ
    (fun n => n 0^4+n 1^4) (by fun_prop)
  simp_rw [hEighth] at hE
  have E₁ := direction_integral_add (hX.add hY) (hXY.const_mul 6)
  simp only [Pi.add_apply] at E₁
  rw [integral_const_mul,E₁,direction_integral_add hX hY,integral_const_mul,hA₁] at hE
  have hSphere : (∫ n,(n 0^2+n 1^2+n 2^2)^2 ∂μ)=(1:ℝ) := by
    have H : (fun n : Direction => (n 0^2+n 1^2+n 2^2)^2) =ᵐ[μ] fun _ => (1:ℝ) := by
      filter_upwards [h.onSphere] with n hn
      rw [hn,one_pow]
    rw [integral_congr_ae H,integral_const]
    simp
  have eq (n : Direction) : (n 0^2+n 1^2+n 2^2)^2 =
      (n 0^4+n 1^4+n 2^4)+2*(n 0^2*n 1^2+n 1^2*n 2^2+n 0^2*n 2^2) := by ring
  simp_rw [eq] at hSphere
  have Q₀ := direction_integral_add ((hX.add hY).add hZ) (((hXY.add hYZ).add hXZ).const_mul 2)
  have Q₁ := direction_integral_add (hX.add hY) hZ
  have Q₂ := direction_integral_add (hXY.add hYZ) hXZ
  simp only [Pi.add_apply] at Q₀ Q₁ Q₂
  rw [Q₀,Q₁,direction_integral_add hX hY,integral_const_mul,
    Q₂,direction_integral_add hXY hYZ,hA₂,hA₁,hB₂,hB₁] at hSphere
  have hA : (∫ n,n 0^4 ∂μ)=1/5 := by linarith
  have hB : (∫ n,n 0^2*n 1^2 ∂μ)=1/15 := by linarith
  rw [hA₂,hA₁,hB₂,hB₁,hA,hB]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def directionCovariance (μ : Measure Direction) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => ∫ n,directionStrain n i*directionStrain n j ∂μ

private def halfXSigns : Fin 5→ℝ := ![1,1,-1,-1,1]
private def halfYSigns : Fin 5→ℝ := ![1,1,-1,1,-1]

private theorem halfX_strain (n : Direction) (i : Fin 5) :
    directionStrain (directionHalfX n) i=halfXSigns i*directionStrain n i := by
  fin_cases i <;> simp [directionStrain,directionHalfX,halfXSigns,strainRay] <;> ring

private theorem halfY_strain (n : Direction) (i : Fin 5) :
    directionStrain (directionHalfY n) i=halfYSigns i*directionStrain n i := by
  fin_cases i <;> simp [directionStrain,directionHalfY,halfYSigns,strainRay] <;> ring

private theorem covariance_killed (μ : Measure Direction)
    (R : Direction→Direction) (hR : Continuous R) (hmap : Measure.map R μ=μ)
    (signs : Fin 5→ℝ) (hS : ∀ n i,directionStrain (R n) i=signs i*directionStrain n i)
    (i j : Fin 5) (hneg : signs i*signs j = -1) :
    directionCovariance μ i j = 0 := by
  have H := direction_average_invariant μ R hR hmap
    (fun n => directionStrain n i*directionStrain n j)
    ((dirStrain_continuous i).mul (dirStrain_continuous j))
  have he (n : Direction) :
      directionStrain (R n) i*directionStrain (R n) j =
        (-1)*(directionStrain n i*directionStrain n j) := by
    rw [hS,hS,← hneg]
    ring
  simp_rw [he] at H
  rw [integral_const_mul] at H
  unfold directionCovariance
  linarith

theorem actual_isotropic_pressure_covariance (μ : Measure Direction) [IsProbabilityMeasure μ]
    (h : IsotropicPressureDirections μ) :
    directionCovariance μ=(1/15:ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  obtain ⟨hX,hY,hZ,hXY,hYZ,hXZ⟩ := isotropic_actual_fourth_moments μ h
  have IX := direction_cont_integrable μ h (fun n => n 0^4) (by fun_prop)
  have IY := direction_cont_integrable μ h (fun n => n 1^4) (by fun_prop)
  have IZ := direction_cont_integrable μ h (fun n => n 2^4) (by fun_prop)
  have IXY := direction_cont_integrable μ h (fun n => n 0^2*n 1^2) (by fun_prop)
  have IYZ := direction_cont_integrable μ h (fun n => n 1^2*n 2^2) (by fun_prop)
  have IXZ := direction_cont_integrable μ h (fun n => n 0^2*n 2^2) (by fun_prop)
  have h00 : directionCovariance μ 0 0=1/15 := by
    have E (n : Direction) : directionStrain n 0*directionStrain n 0 =
        (1/4:ℝ)*(n 0^4+n 1^4-2*(n 0^2*n 1^2)) := by
      simp only [directionStrain,strainRay,Matrix.cons_val_zero]
      ring
    unfold directionCovariance
    simp_rw [E]
    have T := direction_integral_sub (IX.add IY) (IXY.const_mul 2)
    simp only [Pi.add_apply] at T
    rw [integral_const_mul,T,direction_integral_add IX IY,integral_const_mul,hX,hY,hXY]
    norm_num
  have h11 : directionCovariance μ 1 1=1/15 := by
    have E (n : Direction) : directionStrain n 1*directionStrain n 1 =
        (1/12:ℝ)*((n 0^4+n 1^4+4*n 2^4)+2*(n 0^2*n 1^2)-4*(n 0^2*n 2^2+n 1^2*n 2^2)) := by
      change ((n 0^2+n 1^2-2*n 2^2)/(2*Real.sqrt 3))*((n 0^2+n 1^2-2*n 2^2)/(2*Real.sqrt 3))=_
      rw [← mul_div_mul_comm,show (2*Real.sqrt (3:ℝ))*(2*Real.sqrt 3)=12 by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]]
      ring
    unfold directionCovariance
    simp_rw [E]
    have T₀ := direction_integral_sub (((IX.add IY).add (IZ.const_mul 4)).add (IXY.const_mul 2))
      ((IXZ.add IYZ).const_mul 4)
    have T₁ := direction_integral_add ((IX.add IY).add (IZ.const_mul 4)) (IXY.const_mul 2)
    have T₂ := direction_integral_add (IX.add IY) (IZ.const_mul 4)
    simp only [Pi.add_apply] at T₀ T₁ T₂
    rw [integral_const_mul,T₀,T₁,T₂,direction_integral_add IX IY,integral_const_mul,
      integral_const_mul,integral_const_mul,direction_integral_add IXZ IYZ,hX,hY,hZ,hXY,hXZ,hYZ]
    norm_num
  have h01 : directionCovariance μ 0 1=0 := by
    have E (n : Direction) : directionStrain n 0*directionStrain n 1 =
        (1/(4*Real.sqrt 3))*(n 0^4-n 1^4-2*(n 0^2*n 2^2)+2*(n 1^2*n 2^2)) := by
      change ((n 0^2-n 1^2)/2)*((n 0^2+n 1^2-2*n 2^2)/(2*Real.sqrt 3))=_
      have hr : Real.sqrt (3:ℝ)≠0 := by positivity
      field_simp [hr]
      <;> ring
    unfold directionCovariance
    simp_rw [E]
    have T₀ := direction_integral_add ((IX.sub IY).sub (IXZ.const_mul 2)) (IYZ.const_mul 2)
    have T₁ := direction_integral_sub (IX.sub IY) (IXZ.const_mul 2)
    simp only [Pi.sub_apply] at T₀ T₁
    rw [integral_const_mul,T₀,T₁,direction_integral_sub IX IY,integral_const_mul,
      integral_const_mul,hX,hY,hXZ,hYZ]
    ring
  have h10 : directionCovariance μ 1 0=0 := by
    unfold directionCovariance at *
    simpa only [mul_comm] using h01
  have h22 : directionCovariance μ 2 2=1/15 := by
    have E (n : Direction) : directionStrain n 2*directionStrain n 2=n 0^2*n 1^2 := by
      simp [directionStrain,strainRay]; ring
    simpa only [directionCovariance,E] using hXY
  have h33 : directionCovariance μ 3 3=1/15 := by
    have E (n : Direction) : directionStrain n 3*directionStrain n 3=n 0^2*n 2^2 := by
      simp [directionStrain,strainRay]; ring
    simpa only [directionCovariance,E] using hXZ
  have h44 : directionCovariance μ 4 4=1/15 := by
    have E (n : Direction) : directionStrain n 4*directionStrain n 4=n 1^2*n 2^2 := by
      simp [directionStrain,strainRay]; ring
    simpa only [directionCovariance,E] using hYZ
  have ZX i j := covariance_killed μ directionHalfX halfX_continuous h.halfX halfXSigns halfX_strain i j
  have ZY i j := covariance_killed μ directionHalfY halfY_continuous h.halfY halfYSigns halfY_strain i j
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.smul_apply,Matrix.one_apply,Fin.mk.injEq] <;>
    first
      | exact h00
      | exact h11
      | exact h22
      | exact h33
      | exact h44
      | exact h01
      | exact h10
      | (apply ZX; norm_num [halfXSigns]; done)
      | (apply ZY; norm_num [halfYSigns]; done)

theorem actual_isotropic_pressure_eigenvalues (μ : Measure Direction) [IsProbabilityMeasure μ]
    (h : IsotropicPressureDirections μ) (density w : ℝ) :
    (density*w) • directionCovariance μ =
      (density*w/15) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  rw [actual_isotropic_pressure_covariance μ h,smul_smul]
  congr 1
  ring

def directionStaticTensor (μ : Measure Direction) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ n,n i*n j ∂μ

theorem actual_isotropic_static_direction_tensor (μ : Measure Direction) [IsProbabilityMeasure μ]
    (h : IsotropicPressureDirections μ) :
    directionStaticTensor μ=(1/3:ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have A₁ : (∫ n,n 1^2 ∂μ)=(∫ n,n 0^2 ∂μ) := by
    simpa [directionCycle] using direction_average_invariant μ _ cycle_continuous h.cycle
      (fun n => n 0^2) (by fun_prop)
  have A₂ : (∫ n,n 2^2 ∂μ)=(∫ n,n 1^2 ∂μ) := by
    simpa [directionCycle] using direction_average_invariant μ _ cycle_continuous h.cycle
      (fun n => n 1^2) (by fun_prop)
  have I₀ := direction_cont_integrable μ h (fun n => n 0^2) (by fun_prop)
  have I₁ := direction_cont_integrable μ h (fun n => n 1^2) (by fun_prop)
  have I₂ := direction_cont_integrable μ h (fun n => n 2^2) (by fun_prop)
  have H : (∫ n,n 0^2+n 1^2+n 2^2 ∂μ)=1 := by
    rw [integral_congr_ae h.onSphere]
    simp
  have H₀ := direction_integral_add (I₀.add I₁) I₂
  simp only [Pi.add_apply] at H₀
  rw [H₀,direction_integral_add I₀ I₁,A₂,A₁] at H
  have h₀ : directionStaticTensor μ 0 0=1/3 := by
    unfold directionStaticTensor
    simp_rw [← pow_two]
    linarith
  have h₁ : directionStaticTensor μ 1 1=1/3 := by
    unfold directionStaticTensor at *
    simpa only [← pow_two,A₁] using h₀
  have h₂ : directionStaticTensor μ 2 2=1/3 := by
    unfold directionStaticTensor at *
    simpa only [← pow_two,A₂,A₁] using h₀
  have Z (R : Direction→Direction) (hR : Continuous R) (hp : Measure.map R μ=μ) (i j : Fin 3)
      (hs : ∀ n,(R n) i*(R n) j=-(n i*n j)) : directionStaticTensor μ i j=0 := by
    have J := direction_average_invariant μ R hR hp (fun n => n i*n j) (by fun_prop)
    simp_rw [hs,integral_neg] at J
    unfold directionStaticTensor
    linarith
  have h01 : directionStaticTensor μ 0 1=0 :=
    Z _ halfX_continuous h.halfX _ _ (fun n => by change n 0*(-n 1)=_; ring)
  have h02 : directionStaticTensor μ 0 2=0 :=
    Z _ halfX_continuous h.halfX _ _ (fun n => by change n 0*(-n 2)=_; ring)
  have h12 : directionStaticTensor μ 1 2=0 :=
    Z _ halfY_continuous h.halfY _ _ (fun n => by change n 1*(-n 2)=_; ring)
  have symm (i j : Fin 3) : directionStaticTensor μ i j=directionStaticTensor μ j i := by
    unfold directionStaticTensor
    simp only [mul_comm]
  have h10 := (symm 1 0).trans h01
  have h20 := (symm 2 0).trans h02
  have h21 := (symm 2 1).trans h12
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply,Matrix.one_apply,Fin.mk.injEq] <;>
    first | exact h₀ | exact h₁ | exact h₂ | exact h01 | exact h10 | exact h02 | exact h20 | exact h12 | exact h21

theorem nonzero_axial_tension_changes_its_static_tensor (μ : Measure Direction)
    [IsProbabilityMeasure μ] (h : IsotropicPressureDirections μ) (n : Direction)
    (p : ℝ) (hp : p≠0) :
    p • directionStaticTensor μ ≠ p • Matrix.vecMulVec n n := by
  rw [actual_isotropic_static_direction_tensor μ h,smul_smul]
  intro H
  have entry i j := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) H
  have h0 := entry 0 0
  have h1 := entry 1 1
  have h01 := entry 0 1
  simp [Matrix.smul_apply,Matrix.one_apply,Matrix.vecMulVec_apply,smul_eq_mul] at h0 h1 h01
  have h0' := (h0.resolve_right hp).symm
  have h1' := (h1.resolve_right hp).symm
  rcases h01.resolve_left hp with hz|hz
  · rw [hz,zero_mul] at h0'
    norm_num at h0'
  · rw [hz,zero_mul] at h1'
    norm_num at h1'

#print axioms isotropic_actual_fourth_moments
#print axioms actual_isotropic_pressure_covariance
#print axioms actual_isotropic_pressure_eigenvalues
#print axioms actual_isotropic_static_direction_tensor
#print axioms nonzero_axial_tension_changes_its_static_tensor
end SAQG.Full.Dynamics.PressureShare
