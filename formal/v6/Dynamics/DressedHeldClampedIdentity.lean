import Dynamics.DressedDiracSpinGraph

/-! Direct kernel-sized identity underlying the held-Y second
ground-energy cancellation in §18.10. It uses the actual signed body's
Dirac and paired complex scalar first insertions, not a held-energy
perturbation premise. The static oscillator average is separate. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => ι×Copy

private theorem mounted_dirac_E_positive (k μ : ℝ) (hμ : μ≠0) : 0<mountedDiracE k μ :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hμ))

private theorem mounted_dirac_plus_shift_positive (k μ : ℝ) (hμ : μ≠0) :
    0<mountedDiracE k μ+k := by
  have hQ := mounted_dirac_energy_square k μ
  have hE := mounted_dirac_E_positive k μ hμ
  have hμ2 := sq_pos_of_ne_zero hμ
  by_contra! h
  have h2 := mul_nonneg (neg_nonneg.mpr h) (show 0≤mountedDiracE k μ-k by linarith)
  nlinarith

theorem native_dirac_spin_overlap_norm_squared (k μ ν : ℝ) (hμ : μ≠0) (hν : ν≠0) :
    let E := mountedDiracE k μ
    let F := mountedDiracE k ν
    ‖mountedDiracSpinMatrixElement (mountedDiracPlus k μ) (mountedDiracMinus k ν)‖^2 =
      (1+(k^2+μ*ν)/(E*F))/2 := by
  intro E F
  let a := E+k
  let b := F+k
  let n := mountedDiracNorm k μ
  let m := mountedDiracNorm k ν
  have hE : 0<E := mounted_dirac_E_positive k μ hμ
  have hF : 0<F := mounted_dirac_E_positive k ν hν
  have ha : 0<a := mounted_dirac_plus_shift_positive k μ hμ
  have hb : 0<b := mounted_dirac_plus_shift_positive k ν hν
  have hn : 0<n := mounted_dirac_norm_positive k μ hμ
  have hm : 0<m := mounted_dirac_norm_positive k ν hν
  have h1 : μ^2=a*(E-k) := by
    change μ^2=(mountedDiracE k μ+k)*(mountedDiracE k μ-k)
    nlinarith only [mounted_dirac_energy_square k μ]
  have h2 : ν^2=b*(F-k) := by
    change ν^2=(mountedDiracE k ν+k)*(mountedDiracE k ν-k)
    nlinarith only [mounted_dirac_energy_square k ν]
  have hN : n^2=2*E*a := by
    have hh : n^2=a^2+μ^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hh,h1]
    dsimp [a]
    ring
  have hM : m^2=2*F*b := by
    have hh : m^2=b^2+ν^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hh,h2]
    dsimp [b]
    ring
  have hc : mountedDiracSpinMatrixElement (mountedDiracPlus k μ) (mountedDiracMinus k ν) =
      Complex.I*((( -(a*b+μ*ν)/(n*m):ℝ):ℂ)) := by
    rw [mounted_dirac_signed_spin_matrix_entry]
    simp only [mountedDiracPlus,mountedDiracMinus,mountedDiracPlusRaw,mountedDiracMinusRaw,
      Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_add]
    dsimp [a,b,n,m,E,F]
    push_cast
    ring
  rw [hc,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,neg_sq,mul_pow,hN,hM]
  have hh : (a*b+μ*ν)^2=2*a*b*(E*F+k^2+μ*ν) := by
    calc
      _ = a^2*b^2+2*a*b*μ*ν+μ^2*ν^2 := by ring
      _ = _ := by rw [h1,h2]; dsimp [a,b]; ring
  rw [hh]
  field_simp [hE.ne',hF.ne',ha.ne',hb.ne'] <;> ring

theorem actual_held_pair_clamped_numerator (k μ ν : ℝ) (hμ : μ≠0) (hν : ν≠0) :
    let E := mountedDiracE k μ
    let F := mountedDiracE k ν
    2*(‖mountedDiracSpinMatrixElement (mountedDiracPlus k μ) (mountedDiracMinus k ν)‖^2+
      (μ-ν)^2/(4*E*F))/(E+F)=(E⁻¹+F⁻¹)/2 := by
  intro E F
  have hE : 0<E := mounted_dirac_E_positive k μ hμ
  have hF : 0<F := mounted_dirac_E_positive k ν hν
  have hSum : 0<E+F := add_pos hE hF
  have h1 : E^2=k^2+μ^2 := mounted_dirac_energy_square k μ
  have h2 : F^2=k^2+ν^2 := mounted_dirac_energy_square k ν
  rw [show ‖mountedDiracSpinMatrixElement (mountedDiracPlus k μ) (mountedDiracMinus k ν)‖^2=
    (1+(k^2+μ*ν)/(E*F))/2 from native_dirac_spin_overlap_norm_squared k μ ν hμ hν]
  have hh : k^2+μ*ν+(μ-ν)^2/2=(E^2+F^2)/2 := by nlinarith only [h1,h2]
  have hCombined : 2*((1+(k^2+μ*ν)/(E*F))/2+(μ-ν)^2/(4*E*F))=
      1+(k^2+μ*ν+(μ-ν)^2/2)/(E*F) := by
    field_simp [hE.ne',hF.ne'] <;> ring
  rw [hCombined,hh]
  field_simp [hE.ne',hF.ne',hSum.ne'] <;> ring

def actualHeldPairSpectralWeight (S : SpectralPort ι) (x a b k : ℝ)
    (W : Matrix M M ℝ) (i j : M) : ℝ :=
  let μ := actualMountBodyEigenvalue S x a b
  let E := actualMountMatterEnergy S x a b k
  (W i j)^2*(‖mountedDiracSpinMatrixElement (mountedDiracPlus k (μ i)) (mountedDiracMinus k (μ j))‖^2+
    (μ i-μ j)^2/(4*E i*E j))

theorem actual_held_clamped_graph_identity (S : SpectralPort ι) (x a b k : ℝ)
    (W : Matrix M M ℝ) (hW : Wᵀ=W) :
    let E := actualMountMatterEnergy S x a b k
    2*(∑ i, ∑ j, actualHeldPairSpectralWeight S x a b k W i j/(E i+E j))=
      ∑ i, (W*W) i i/E i := by
  intro E
  let μ := actualMountBodyEigenvalue S x a b
  have hsym (i j : M) : W i j=W j i := by
    have hh := congrArg (fun Q : Matrix M M ℝ=>Q j i) hW
    exact hh
  have hp (i j : M) :
      2*(actualHeldPairSpectralWeight S x a b k W i j/(E i+E j))=
        (W i j)^2/(2*E i)+(W j i)^2/(2*E j) := by
    have h := actual_held_pair_clamped_numerator k (μ i) (μ j)
      (actual_mount_body_eigenvalue_ne_zero S x a b i) (actual_mount_body_eigenvalue_ne_zero S x a b j)
    change 2*(‖mountedDiracSpinMatrixElement (mountedDiracPlus k (μ i)) (mountedDiracMinus k (μ j))‖^2+
      (μ i-μ j)^2/(4*E i*E j))/(E i+E j)=((E i)⁻¹+(E j)⁻¹)/2 at h
    calc
      _ = (W i j)^2*(2*(‖mountedDiracSpinMatrixElement (mountedDiracPlus k (μ i))
            (mountedDiracMinus k (μ j))‖^2+(μ i-μ j)^2/(4*E i*E j))/(E i+E j)) := by
        unfold actualHeldPairSpectralWeight μ E
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [h,←hsym i j]; simp only [div_eq_mul_inv]; ring
  calc
    _ = ∑ i, ∑ j, ((W i j)^2/(2*E i)+(W j i)^2/(2*E j)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum,hp]
    _ = (∑ i, ∑ j, (W i j)^2/(2*E i))+(∑ j, ∑ i, (W i j)^2/(2*E i)) := by
      simp_rw [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, (W i j)^2/E i := by
      rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
        (f:=fun j i : M => (W i j)^2/(2*E i)),←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hE : 0<E i := actual_mount_matter_energy_positive S x a b k i
      field_simp [hE.ne'] <;> ring
    _ = _ := by
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [←hsym i j,pow_two]

#print axioms native_dirac_spin_overlap_norm_squared
#print axioms actual_held_pair_clamped_numerator
#print axioms actual_held_clamped_graph_identity
end SAQG.Full.Dynamics
