import Quantum.Section14RecenterLocalExp
import Quantum.Section14FiveCoordJetAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! §14 physical chart recentering, in dependency order: determinant branch,
actual metric congruence differentiation, spatial fibers, compact fibers. -/


/-! The ambient inverse logarithm lands on the true five-component
trace-free real-symmetric sectors after the physical recentering:
the real trace follows from the determinant exactly, and the compact
trace follows from the same determinant with its near-identity
integer branch fixed by continuity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm Topology
open Matrix NormedSpace Set Filter
namespace SAQG.Quantum

theorem section14HermitianDetExp {K : Type} [RCLike K]
    (A : Section14Mat K) (hA : A.IsHermitian) (z : K) :
    (exp (z • A)).det=exp (z*A.trace) := by
  let u := hA.eigenvectorUnitary
  let U : Section14Mat K := u
  let e := fun i => (hA.eigenvalues i : K)
  have hu : IsUnit U := Unitary.isUnit_coe (U := u)
  have hU : U⁻¹=star U := Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self u)
  have he : A=U*diagonal e*U⁻¹ := by rw [hU]; exact hA.spectral_theorem
  have hd : U.det*U⁻¹.det=1 := by
    rw [←Matrix.det_mul,hU]
    change (U*star U).det=_
    simp [U,Unitary.coe_mul_star_self u]
  have hTr : (diagonal e).trace=A.trace := by
    rw [Matrix.trace_diagonal,hA.trace_eq_sum_eigenvalues]
  have he' : z • A=U*(z • diagonal e)*U⁻¹ := by
    nth_rewrite 1 [he]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  calc
    (exp (z • A)).det=(exp (z • diagonal e)).det := by
      have hExp : exp (z • A)=U*exp (z • diagonal e)*U⁻¹ :=
        (congrArg (fun Z : Section14Mat K => exp Z) he').trans (Matrix.exp_conj U (z • diagonal e) hu)
      rw [hExp,Matrix.det_mul,Matrix.det_mul,mul_right_comm,hd,one_mul]
    _ = exp (z*A.trace) := by
      have hZ : z • diagonal e=diagonal (fun i => z*e i) := (Matrix.diagonal_smul z e).symm
      have hE := Matrix.exp_diagonal (fun i => z*e i)
      have hD := congrArg (fun Q : Section14Mat K => Q.det) hE
      change (exp (diagonal (fun i => z*e i))).det=(diagonal (exp (fun i => z*e i))).det at hD
      rw [Matrix.det_diagonal] at hD
      simp only [Pi.coe_exp] at hD
      calc
        _ = (exp (diagonal (fun i => z*e i))).det := congrArg (fun Q : Section14Mat K => (exp Q).det) hZ
        _ = ∏ i, exp (z*e i) := hD
        _ = exp (z*A.trace) := by
          rw [←NormedSpace.exp_sum,←Finset.mul_sum]
          change exp (z*(diagonal e).trace)=_
          rw [hTr]

theorem section14RealLocalLog_traceFree :
    ∀ᶠ A in 𝓝 (1:Section14Mat ℝ), Aᵀ=A → A.det=1 →
      (section14MatrixLogNearIdentity ℝ A).trace=0 := by
  filter_upwards [section14MatrixLogNearIdentity_transpose ℝ,section14MatrixLogNearIdentity_exp ℝ]
    with A hSym hExp hA hDet
  let L := section14MatrixLogNearIdentity ℝ A
  have hHerm : L.IsHermitian := by
    change Lᴴ=L
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSym hA
  have h := section14HermitianDetExp L hHerm 1
  change exp L=A at hExp
  rw [one_smul,one_mul,hExp,hDet] at h
  rw [←Real.exp_eq_exp_ℝ,eq_comm,Real.exp_eq_one_iff] at h
  exact h

theorem section14SymmSkewHermitian_is_imaginary (L : Section14Mat ℂ)
    (hSym : Lᵀ=L) (hSkew : Lᴴ = -L) :
    ∃ H : Section14Mat ℝ, Hᵀ=H ∧ L=Complex.I • H.map Complex.ofReal := by
  let H : Section14Mat ℝ := L.map Complex.im
  have h₀ (i j : Triplet) : L j i=L i j :=
    congrArg (fun Z : Section14Mat ℂ => Z i j) hSym
  refine ⟨H,?_,?_⟩
  · ext i j
    exact congrArg Complex.im (h₀ i j)
  · ext i j
    have hK := congrArg (fun Z : Section14Mat ℂ => (Z i j).re) hSkew
    simp [Matrix.conjTranspose_apply,h₀,Complex.star_def] at hK
    apply Complex.ext
    · simp only [H,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Complex.mul_re,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
      linarith
    · simp [H,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Complex.mul_im]

private theorem section14ExpOne_trace_branch (z : ℂ) (hz : Complex.exp z=1)
    (hn : |z.im|<2*Real.pi) : z=0 := by
  obtain ⟨n,he⟩ := Complex.exp_eq_one_iff.mp hz
  have hi : z.im=(n:ℝ)*(2*Real.pi) := by
    simpa [Complex.mul_im,Complex.mul_re] using congrArg Complex.im he
  have hzero : n=0 := by
    by_contra hnz
    have hn₁ : (1:ℝ)≤|(n:ℝ)| := by exact_mod_cast (Int.one_le_abs hnz)
    have hB := mul_le_mul_of_nonneg_right hn₁ (by positivity : 0≤2*Real.pi)
    rw [hi,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hn
    linarith
  simp [he,hzero]

theorem section14CompactLocalLog_traceFree :
    ∀ᶠ A in 𝓝 (1:Section14Mat ℂ), Aᵀ=A → Aᴴ=A⁻¹ → A.det=1 →
      ∃ H : Section14Mat ℝ, Hᵀ=H ∧ H.trace=0 ∧
        section14MatrixLogNearIdentity ℂ A=Complex.I • H.map Complex.ofReal := by
  let L := section14MatrixLogNearIdentity ℂ
  have hL := (section14MatrixLogNearIdentity_smooth ℂ).continuousAt
  have hTrace : Continuous (fun Q : Section14Mat ℂ => |Q.trace.im|) := by
    apply Continuous.abs
    exact Complex.continuous_im.comp
      (continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i)
  have hLimit : Tendsto (fun A => |(L A).trace.im|) (𝓝 1) (𝓝 0) := by
    have hh := (hTrace.tendsto (L 1)).comp hL.tendsto
    simpa [L,Function.comp_def,section14MatrixLogNearIdentity_zero] using hh
  have hSmall := hLimit.eventually_lt_const (by positivity : 0<2*Real.pi)
  filter_upwards [hSmall,section14MatrixLogNearIdentity_transpose ℂ,
    section14MatrixLogNearIdentity_unitary,section14MatrixLogNearIdentity_exp ℂ] with
      A hSmallA hSym hSkew hExp hA hU hD
  obtain ⟨H,hH,hLift⟩ := section14SymmSkewHermitian_is_imaginary (L A) (hSym hA) (hSkew hU)
  have hHerm : (H.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.map_apply,Complex.star_def,Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrArg (fun X : Section14Mat ℝ => X i j) hH)
  have hTraceMap : (H.map Complex.ofReal).trace = (H.trace:ℂ) := by
    change (∑ i, ((H i i : ℝ) : ℂ)) = ((∑ i, H i i : ℝ) : ℂ)
    rw [Complex.ofReal_sum]
  have hD' := section14HermitianDetExp (H.map Complex.ofReal) hHerm Complex.I
  change exp (L A)=A at hExp
  rw [←hLift,hExp,hD,hTraceMap] at hD'
  have hTraceIm : (L A).trace.im=(Complex.I*(H.trace:ℂ)).im := by
    rw [hLift,Matrix.trace_smul,smul_eq_mul,hTraceMap]
  have hSmall' : |(Complex.I*(H.trace:ℂ)).im|<2*Real.pi := by rwa [←hTraceIm]
  have hExpC : Complex.exp (Complex.I*(H.trace:ℂ))=1 := by rw [Complex.exp_eq_exp_ℂ]; exact hD'.symm
  have hZero := section14ExpOne_trace_branch _ hExpC hSmall'
  have he : H.trace=0 := by simpa [Complex.mul_im] using congrArg Complex.im hZero
  exact ⟨H,hH,he,hLift⟩

#print axioms section14HermitianDetExp
#print axioms section14RealLocalLog_traceFree
#print axioms section14CompactLocalLog_traceFree
end SAQG.Quantum


/-! Exact Fréchet derivatives for the two actual §14 charts, and their
metric pullback under a differentiable recentering proved by ordinary
uniqueness of the derivative of congruent matrix curves. There is no
assumption of curvature or preservation of the kinetic form. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm Topology ContDiff
open Matrix NormedSpace Filter Set
namespace SAQG.Quantum

local notation "E" => Section14ChartCoord
local notation "M" => Section14RealMatrix
local notation "MC" => Section14Mat ℂ

noncomputable def section14CoordMatrixCLM : E →L[ℝ] M :=
  ({toFun := section14SymmTraceFreeMatrix
    map_add' := section14CoordMatrix_add
    map_smul' := section14CoordMatrix_smul} : E →ₗ[ℝ] M).toContinuousLinearMap

noncomputable def section14MatrixOfRealCLM : M →L[ℝ] MC :=
  ({toFun := fun X => X.map Complex.ofReal
    map_add' := by
      intro X Y
      ext i j
      simp [Matrix.map_apply]
    map_smul' := by
      intro a X
      ext i j
      simp [Matrix.map_apply,Matrix.smul_apply,Complex.real_smul]} : M →ₗ[ℝ] MC).toContinuousLinearMap

noncomputable def section14SpatialExpArgCLM : E →L[ℝ] M := (2:ℝ) • section14CoordMatrixCLM

noncomputable def section14CompactExpArgCLM (c : ℝ) : E →L[ℝ] MC :=
  (Complex.I*(c:ℂ)) • (section14MatrixOfRealCLM.comp section14CoordMatrixCLM)

theorem section14SpatialChartPoint_smooth : ContDiff ℝ 3 section14SpatialChartPoint := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact ((NormedSpace.exp_analytic (𝕂 := ℝ) (section14SpatialExpArgCLM p)).contDiffAt).comp p
    section14SpatialExpArgCLM.contDiff.contDiffAt

theorem section14CompactChartPoint_smooth (c : ℝ) : ContDiff ℝ 3 (section14CompactChartPoint c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have h : ContDiffAt ℂ 3 (fun A : MC => exp A) (section14CompactExpArgCLM c p) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).contDiffAt
  exact (h.restrict_scalars ℝ).comp p (section14CompactExpArgCLM c).contDiff.contDiffAt

theorem section14SpatialChartPoint_hasFDeriv (p : E) :
    HasFDerivAt section14SpatialChartPoint
      ((section14ExpFD (section14SpatialExpArgCLM p)).comp section14SpatialExpArgCLM) p :=
  (section14ExpFD_valid (section14SpatialExpArgCLM p)).comp p section14SpatialExpArgCLM.hasFDerivAt

theorem section14CompactChartPoint_hasFDeriv (c : ℝ) (p : E) :
    HasFDerivAt (section14CompactChartPoint c)
      (((section14ExpFD (section14CompactExpArgCLM c p)).restrictScalars ℝ).comp
        (section14CompactExpArgCLM c)) p :=
  ((section14ExpFD_valid (section14CompactExpArgCLM c p)).restrictScalars ℝ).comp p
    (section14CompactExpArgCLM c).hasFDerivAt

theorem section14SpatialChartPoint_rate_chain (r : E → E) (p H : E)
    (hr : DifferentiableAt ℝ r p) :
    HasDerivAt (fun t : ℝ => section14SpatialChartPoint (r (p+t • H)))
      (section14SpatialChartRate (r p) (fderiv ℝ r p H)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => p+t • H) H 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const H).const_add p
  have hR := hr.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hD := (section14SpatialChartPoint_hasFDeriv (r p)).comp_hasDerivAt_of_eq 0 hR (by simp)
  simpa [Function.comp_def,section14SpatialChartRate,section14SpatialExpArgCLM,section14CoordMatrixCLM]
    using hD

theorem section14CompactChartPoint_rate_chain (c : ℝ) (r : E → E) (p H : E)
    (hr : DifferentiableAt ℝ r p) :
    HasDerivAt (fun t : ℝ => section14CompactChartPoint c (r (p+t • H)))
      (section14CompactChartRate c (r p) (fderiv ℝ r p H)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => p+t • H) H 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const H).const_add p
  have hR := hr.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hD := (section14CompactChartPoint_hasFDeriv c (r p)).comp_hasDerivAt_of_eq 0 hR (by simp)
  simpa [Function.comp_def,section14CompactChartRate,section14CompactExpArgCLM,section14CoordMatrixCLM,
    section14MatrixOfRealCLM] using hD

theorem section14SpatialChart_recenter_metric (r : E → E) (G : M) (p H K : E)
    (hG : IsUnit G.det) (hr : DifferentiableAt ℝ r p)
    (he : (fun u => section14SpatialChartPoint (r u)) =ᶠ[𝓝 p]
      (fun u => G*section14SpatialChartPoint u*Gᵀ)) :
    section14SpatialChartMetric (r p) (fderiv ℝ r p H) (fderiv ℝ r p K)=
      section14SpatialChartMetric p H K := by
  have hRate (X : E) : section14SpatialChartRate (r p) (fderiv ℝ r p X)=
      G*section14SpatialChartRate p X*Gᵀ := by
    have hNear : Tendsto (fun t : ℝ => p+t • X) (𝓝 0) (𝓝 p) := by
      have hLine : Continuous (fun t : ℝ => p+t • X) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul,add_zero] using hLine.tendsto (0:ℝ)
    have hEq := he.comp_tendsto hNear
    exact (section14SpatialChartPoint_rate_chain r p X hr).unique
      (((section14ActualSpatialChartRate p X).const_mul G).mul_const Gᵀ |>.congr_of_eventuallyEq hEq)
  unfold section14SpatialChartMetric
  have hP := he.eq_of_nhds
  change section14SpatialChartPoint (r p)=G*section14SpatialChartPoint p*Gᵀ at hP
  rw [hP,hRate H,hRate K,section14SPDMetric_congruence G _ _ _ hG]

theorem section14CompactChart_recenter_metric (c : ℝ) (r : E → E) (G : MC) (p H K : E)
    (hG : Gᴴ*G=1) (hr : DifferentiableAt ℝ r p)
    (he : (fun u => section14CompactChartPoint c (r u)) =ᶠ[𝓝 p]
      (fun u => G*section14CompactChartPoint c u*Gᵀ)) :
    section14CompactChartMetric c (r p) (fderiv ℝ r p H) (fderiv ℝ r p K)=
      section14CompactChartMetric c p H K := by
  have hRate (X : E) : section14CompactChartRate c (r p) (fderiv ℝ r p X)=
      G*section14CompactChartRate c p X*Gᵀ := by
    have hNear : Tendsto (fun t : ℝ => p+t • X) (𝓝 0) (𝓝 p) := by
      have hLine : Continuous (fun t : ℝ => p+t • X) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [zero_smul,add_zero] using hLine.tendsto (0:ℝ)
    have hEq := he.comp_tendsto hNear
    exact (section14CompactChartPoint_rate_chain c r p X hr).unique
      (((section14ActualCompactChartRate c p X).const_mul G).mul_const Gᵀ |>.congr_of_eventuallyEq hEq)
  unfold section14CompactChartMetric
  rw [hRate H,hRate K,section14CompactFrobenius_congruence G _ _ hG]

#print axioms section14SpatialChartPoint_hasFDeriv
#print axioms section14CompactChartPoint_hasFDeriv
#print axioms section14SpatialChart_recenter_metric
#print axioms section14CompactChart_recenter_metric
end SAQG.Quantum


/-! Recenter the actual positive unimodular exponential chart at any
represented point, with a constant determinant-one congruence and
its true smooth near-identity logarithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm Topology ContDiff
open Matrix NormedSpace Filter Set
namespace SAQG.Quantum

local notation "E" => Section14ChartCoord
local notation "M" => Section14RealMatrix

def section14ChartReadback (A : M) : E :=
  ![A 0 0,A 1 1,A 0 1,A 0 2,A 1 2]

noncomputable def section14ChartReadbackCLM : M →L[ℝ] E :=
  ({toFun := section14ChartReadback
    map_add' := by intro X Y; ext i; fin_cases i <;> rfl
    map_smul' := by intro a X; ext i; fin_cases i <;> rfl} :
     M →ₗ[ℝ] E).toContinuousLinearMap

theorem section14ChartReadback_inverse (A : M) (hA : Aᵀ=A) (hTr : A.trace=0) :
    section14SymmTraceFreeMatrix (section14ChartReadbackCLM A)=A := by
  obtain ⟨p,hp,_⟩ := section14SymmTraceFreeMatrix_exactlyFive A hA hTr
  have hP : section14ChartReadbackCLM A=p := by
    rw [←hp]
    ext i
    fin_cases i <;> rfl
  rw [hP,hp]

private theorem section14SpatialSymmExp_det (B : M) (hS : Bᵀ=B) (hT : B.trace=0) :
    (exp B).det=1 := by
  have hH : B.IsHermitian := by
    change Bᴴ=B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa [hT] using section14HermitianDetExp B hH 1

theorem section14SpatialChartPoint_symm_det (p : E) :
    (section14SpatialChartPoint p)ᵀ=section14SpatialChartPoint p ∧
    (section14SpatialChartPoint p).det=1 := by
  obtain ⟨hS,hT⟩ := section14SymmTraceFreeMatrix_properties p
  have hS' : ((2:ℝ) • section14SymmTraceFreeMatrix p)ᵀ=(2:ℝ) • section14SymmTraceFreeMatrix p :=
    by rw [Matrix.transpose_smul,hS]
  have hT' : ((2:ℝ) • section14SymmTraceFreeMatrix p).trace=0 :=
    by rw [Matrix.trace_smul,hT,smul_zero]
  exact ⟨(Matrix.exp_transpose _).symm.trans (congrArg exp hS'),section14SpatialSymmExp_det _ hS' hT'⟩

theorem section14SpatialChart_has_recenter (p : E) :
    ∃ r : E → E, ∃ G : M, G.det=1 ∧ r p=0 ∧ ContDiffAt ℝ 3 r p ∧
      (fun u => section14SpatialChartPoint (r u)) =ᶠ[𝓝 p]
        (fun u => G*section14SpatialChartPoint u*Gᵀ) := by
  let B := section14SymmTraceFreeMatrix p
  let R : M := exp B
  let G := R⁻¹
  have hR : R.det=1 := section14SpatialSymmExp_det B (section14SymmTraceFreeMatrix_properties p).1
    (section14SymmTraceFreeMatrix_properties p).2
  have hG : G.det=1 := by rw [Matrix.det_nonsing_inv,hR]; simp
  have hGR : G*R=1 := Matrix.nonsing_inv_mul _ (hR.symm ▸ isUnit_one)
  have hRT : Rᵀ=R := by
    have hB : Bᵀ=B := (section14SymmTraceFreeMatrix_properties p).1
    exact (Matrix.exp_transpose B).symm.trans (congrArg (fun Z : M => exp Z) hB)
  have hP : section14SpatialChartPoint p=R*Rᵀ := by
    rw [hRT,section14SpatialChartPoint,two_smul]
    exact NormedSpace.exp_add_of_commute (Commute.refl B)
  let A (u : E) := G*section14SpatialChartPoint u*Gᵀ
  have hA0 : A p=1 := by
    unfold A
    rw [hP]
    calc
      _ = (G*R)*(G*R)ᵀ := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = 1 := by rw [hGR,Matrix.transpose_one,mul_one]
  have hAS (u : E) : (A u)ᵀ=A u := by
    unfold A
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      (section14SpatialChartPoint_symm_det u).1,Matrix.mul_assoc]
  have hAD (u : E) : (A u).det=1 := by
    unfold A
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hG,(section14SpatialChartPoint_symm_det u).2]
    norm_num
  have hASmooth : ContDiffAt ℝ 3 A p :=
    (contDiffAt_const.mul section14SpatialChartPoint_smooth.contDiffAt).mul contDiffAt_const
  let L := section14MatrixLogNearIdentity ℝ
  let r (u : E) := section14ChartReadbackCLM ((1/2:ℝ) • L (A u))
  have hLog : ContDiffAt ℝ 3 L (A p) := by rw [hA0]; exact section14MatrixLogNearIdentity_smooth ℝ
  have hLC : ContDiffAt ℝ 3 (fun u => L (A u)) p := hLog.comp p hASmooth
  have hrSmooth : ContDiffAt ℝ 3 r p :=
    section14ChartReadbackCLM.contDiff.contDiffAt.comp p (hLC.const_smul (1/2:ℝ))
  have hr0 : r p=0 := by simp [r,L,hA0,section14MatrixLogNearIdentity_zero]
  refine ⟨r,G,hG,hr0,hrSmooth,?_⟩
  have hNear : Tendsto A (𝓝 p) (𝓝 1) := by simpa only [hA0] using hASmooth.continuousAt.tendsto
  filter_upwards [hNear.eventually (section14MatrixLogNearIdentity_transpose ℝ),
    hNear.eventually section14RealLocalLog_traceFree,
    hNear.eventually (section14MatrixLogNearIdentity_exp ℝ)] with u hS hT hX
  have hS' : ((1/2:ℝ) • L (A u))ᵀ=(1/2:ℝ) • L (A u) :=
    by rw [Matrix.transpose_smul,hS (hAS u)]
  have hT' : ((1/2:ℝ) • L (A u)).trace=0 := by rw [Matrix.trace_smul,hT (hAS u) (hAD u),smul_zero]
  have hRead := section14ChartReadback_inverse _ hS' hT'
  change exp ((2:ℝ) • section14SymmTraceFreeMatrix (r u))=A u
  rw [show section14SymmTraceFreeMatrix (r u)=(1/2:ℝ) • L (A u) from hRead,smul_smul]
  norm_num
  exact hX

#print axioms section14ChartReadback_inverse
#print axioms section14SpatialChart_has_recenter
end SAQG.Quantum


/-! Recenter the actual compact symmetric-unitary exponential chart.
The compact logarithm is taken on its true trace-free near-identity
branch; the existence is not a freely specified chart hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm Topology ContDiff
open Matrix NormedSpace Filter Set
namespace SAQG.Quantum

local notation "E" => Section14ChartCoord
local notation "M" => Section14RealMatrix
local notation "MC" => Section14Mat ℂ

noncomputable def section14MatrixImagCLM : MC →L[ℝ] M :=
  ({toFun := fun X => X.map Complex.im
    map_add' := by
      intro X Y; ext i j; simp [Matrix.map_apply,Complex.add_im]
    map_smul' := by
      intro a X; ext i j
      simp [Matrix.map_apply,Matrix.smul_apply,Complex.real_smul,Complex.mul_im,smul_eq_mul]} :
    MC →ₗ[ℝ] M).toContinuousLinearMap

private theorem section14UnitaryTranspose_left (G : MC) (hG : G*Gᴴ=1) :
    (Gᵀ)ᴴ*Gᵀ=1 := by
  simpa only [Matrix.transpose_mul,Matrix.transpose_one,Matrix.conjTranspose_transpose,
    Matrix.transpose_conjTranspose] using congrArg Matrix.transpose hG

private theorem section14UnitaryTriple_left (G X : MC)
    (hG : Gᴴ*G=1) (hG' : G*Gᴴ=1) (hX : Xᴴ*X=1) :
    (G*X*Gᵀ)ᴴ*(G*X*Gᵀ)=1 := by
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = (Gᵀ)ᴴ*(Xᴴ*(Gᴴ*G)*X)*Gᵀ := by noncomm_ring
    _ = 1 := by rw [hG,mul_one,hX,mul_one,section14UnitaryTranspose_left G hG']

theorem section14CompactChartPoint_groupRepresentative (c : ℝ) (p : E) :
    ∃ R : MC, R∈Matrix.specialUnitaryGroup Triplet ℂ ∧ section14CompactChartPoint c p=R*Rᵀ := by
  let H := c • section14SymmTraceFreeMatrix p
  have hS : Hᵀ=H := by simp only [H,Matrix.transpose_smul,(section14SymmTraceFreeMatrix_properties p).1]
  have hT : H.trace=0 := by simp only [H,Matrix.trace_smul,(section14SymmTraceFreeMatrix_properties p).2,smul_zero]
  obtain ⟨R,hR,hEq⟩ := section14CompactExponential_congruenceRepresentative H hS hT
  refine ⟨R,hR,?_⟩
  rw [←hEq]
  unfold section14CompactChartPoint
  congr 1
  ext i j
  simp [H,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

theorem section14CompactChartPoint_symm_unit_det (c : ℝ) (p : E) :
    (section14CompactChartPoint c p)ᵀ=section14CompactChartPoint c p ∧
    (section14CompactChartPoint c p)ᴴ*section14CompactChartPoint c p=1 ∧
    (section14CompactChartPoint c p).det=1 := by
  obtain ⟨R,hR,hQ⟩ := section14CompactChartPoint_groupRepresentative c p
  obtain ⟨hu,hD⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hR
  have hU₁ : Rᴴ*R=1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hU₂ : R*Rᴴ=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu
  rw [hQ]
  refine ⟨by simp [Matrix.transpose_mul],?_,by rw [Matrix.det_mul,Matrix.det_transpose,hD,mul_one]⟩
  simpa only [mul_one] using section14UnitaryTriple_left R 1 hU₁ hU₂ (by simp)

theorem section14CompactChart_has_recenter (c : ℝ) (hc : c≠0) (p : E) :
    ∃ r : E → E, ∃ G : MC, Gᴴ*G=1 ∧ r p=0 ∧ ContDiffAt ℝ 3 r p ∧
      (fun u => section14CompactChartPoint c (r u)) =ᶠ[𝓝 p]
        (fun u => G*section14CompactChartPoint c u*Gᵀ) := by
  obtain ⟨R,hR,hQ⟩ := section14CompactChartPoint_groupRepresentative c p
  obtain ⟨hu,hDet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hR
  have hU₁ : Rᴴ*R=1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hU₂ : R*Rᴴ=1 := by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hu
  let G := Rᴴ
  have hG₁ : Gᴴ*G=1 := by simpa only [G,Matrix.conjTranspose_conjTranspose] using hU₂
  have hG₂ : G*Gᴴ=1 := by simpa only [G,Matrix.conjTranspose_conjTranspose] using hU₁
  have hGD : G.det=1 := by simp [G,Matrix.det_conjTranspose,hDet]
  let A (u : E) := G*section14CompactChartPoint c u*Gᵀ
  have hA0 : A p=1 := by
    unfold A
    rw [hQ]
    calc
      _ = (G*R)*(G*R)ᵀ := by rw [Matrix.transpose_mul]; noncomm_ring
      _ = 1 := by rw [show G*R=1 from hU₁,Matrix.transpose_one,mul_one]
  have hAS (u : E) : (A u)ᵀ=A u := by
    unfold A
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      (section14CompactChartPoint_symm_unit_det c u).1,Matrix.mul_assoc]
  have hAU (u : E) : (A u)ᴴ=(A u)⁻¹ :=
    (Matrix.inv_eq_left_inv (section14UnitaryTriple_left G _ hG₁ hG₂
      (section14CompactChartPoint_symm_unit_det c u).2.1)).symm
  have hAD (u : E) : (A u).det=1 := by
    unfold A
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hGD,(section14CompactChartPoint_symm_unit_det c u).2.2]
    norm_num
  have hASmooth : ContDiffAt ℝ 3 A p :=
    (contDiffAt_const.mul (section14CompactChartPoint_smooth c).contDiffAt).mul contDiffAt_const
  let L := section14MatrixLogNearIdentity ℂ
  let r (u : E) := section14ChartReadbackCLM (c⁻¹ • section14MatrixImagCLM (L (A u)))
  have hLog : ContDiffAt ℂ 3 L (A p) := by rw [hA0]; exact section14MatrixLogNearIdentity_smooth ℂ
  have hLC : ContDiffAt ℝ 3 (fun u => L (A u)) p := (hLog.restrict_scalars ℝ).comp p hASmooth
  have hIm : ContDiffAt ℝ 3 (fun u => section14MatrixImagCLM (L (A u))) p :=
    section14MatrixImagCLM.contDiff.contDiffAt.comp p hLC
  have hrSmooth : ContDiffAt ℝ 3 r p :=
    section14ChartReadbackCLM.contDiff.contDiffAt.comp p (hIm.const_smul c⁻¹)
  have hr0 : r p=0 := by simp [r,L,hA0,section14MatrixLogNearIdentity_zero]
  refine ⟨r,G,hG₁,hr0,hrSmooth,?_⟩
  have hNear : Tendsto A (𝓝 p) (𝓝 1) := by simpa only [hA0] using hASmooth.continuousAt.tendsto
  filter_upwards [hNear.eventually section14CompactLocalLog_traceFree,
    hNear.eventually (section14MatrixLogNearIdentity_exp ℂ)] with u hL hX
  obtain ⟨H,hS,hT,hLift⟩ := hL (hAS u) (hAU u) (hAD u)
  change L (A u)=Complex.I • H.map Complex.ofReal at hLift
  have hH : section14MatrixImagCLM (L (A u))=H := by
    change (L (A u)).map Complex.im=H
    rw [hLift]
    ext i j
    simp [Matrix.map_apply,Matrix.smul_apply,Complex.mul_im,smul_eq_mul]
  have hS' : (c⁻¹ • H)ᵀ=c⁻¹ • H := by rw [Matrix.transpose_smul,hS]
  have hT' : (c⁻¹ • H).trace=0 := by rw [Matrix.trace_smul,hT,smul_zero]
  have hRead : section14SymmTraceFreeMatrix (r u)=c⁻¹ • H := by
    unfold r
    rw [hH]
    exact section14ChartReadback_inverse _ hS' hT'
  change exp ((Complex.I*(c:ℂ)) • (section14SymmTraceFreeMatrix (r u)).map Complex.ofReal)=A u
  have hArg : (Complex.I*(c:ℂ)) • (c⁻¹ • H).map Complex.ofReal=L (A u) := by
    rw [hLift]
    ext i j
    simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv]
    have hcc : (c:ℂ)≠0 := by exact_mod_cast hc
    field_simp [hcc] <;> ring
  rw [hRead,hArg]
  exact hX

#print axioms section14CompactChartPoint_groupRepresentative
#print axioms section14CompactChart_has_recenter
end SAQG.Quantum
