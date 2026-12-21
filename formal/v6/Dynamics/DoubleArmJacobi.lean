import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Section 22, the real magnetic-coordinate preparation. A genuine
negative hopping along each edge of the finite magnetic chain gives a
single strictly positive stationary bottom state, not a chosen coherent
vector or an assumed Perron property. -/
noncomputable section
open Matrix Set Filter Topology
namespace SAQG.Full.Dynamics.DoubleArm

variable {n : ℕ}

abbrev State (n : ℕ) := Fin (n+1) → ℝ
abbrev RealLoad (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def normSq (v : State n) : ℝ := v ⬝ᵥ v
def energy (H : RealLoad n) (v : State n) : ℝ := v ⬝ᵥ (H *ᵥ v)

def Adjacent (i j : Fin (n+1)) : Prop := i.val+1=j.val ∨ j.val+1=i.val

theorem adjacent_symm {i j : Fin (n+1)} (h : Adjacent i j) : Adjacent j i := h.symm

theorem normSq_nonneg (v : State n) : 0≤normSq v := by
  unfold normSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem normSq_eq_zero {v : State n} : normSq v=0 ↔ v=0 := by
  unfold normSq dotProduct
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))]
  constructor
  · intro h
    funext i
    exact mul_self_eq_zero.mp (h i (Finset.mem_univ _))
  · rintro rfl
    simp

theorem normSq_scale (t : ℝ) (v : State n) : normSq (t • v)=t^2*normSq v := by
  unfold normSq
  rw [smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem energy_scale (H : RealLoad n) (t : ℝ) (v : State n) :
    energy H (t • v)=t^2*energy H v := by
  unfold energy
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  ring

private theorem normSq_abs (v : State n) : normSq (fun i => |v i|)=normSq v := by
  unfold normSq dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_two,← pow_two,sq_abs]

private theorem energy_expand (H : RealLoad n) (v : State n) :
    energy H v=∑ i, ∑ j, H i j*(v i*v j) := by
  unfold energy dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro i _
  change v i*(∑ j, H i j*v j) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem energy_abs_le (H : RealLoad n) (v : State n)
    (hH : ∀ i j, i≠j → H i j≤0) : energy H (fun i => |v i|)≤energy H v := by
  simp only [energy_expand]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i=j
  · subst j
    rw [← pow_two,← pow_two,sq_abs]
  · exact mul_le_mul_of_nonpos_left (by rw [← abs_mul]; exact le_abs_self _) (hH i j hij)

private theorem compact_unit (n : ℕ) : IsCompact {v : State n | normSq v=1} := by
  have hC : Continuous (normSq (n:=n)) := by unfold normSq dotProduct; fun_prop
  refine IsCompact.of_isClosed_subset (s:=Icc (fun _ : Fin (n+1) => (-1:ℝ)) (fun _ => 1))
    isCompact_Icc (isClosed_eq hC continuous_const) ?_
  intro v hv
  have H (i : Fin (n+1)) : v i*v i≤1 := by
    have hi : v i*v i≤normSq v :=
      Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin (n+1)))) => mul_self_nonneg (v j))
        (Finset.mem_univ i)
    change normSq v=1 at hv
    rwa [hv] at hi
  refine ⟨fun i => ?_,fun i => ?_⟩
  · change (-1:ℝ)≤v i; nlinarith [H i]
  · change v i≤(1:ℝ); nlinarith [H i]

theorem least_unit_energy (H : RealLoad n) :
    ∃ v : State n, normSq v=1 ∧ ∀ w : State n, normSq w=1 → energy H v≤energy H w := by
  have hC : Continuous (energy H) := by
    change Continuous (fun v => energy H v)
    simp_rw [energy_expand]
    fun_prop
  have hN : ({v : State n | normSq v=1}).Nonempty := by
    refine ⟨Pi.single 0 1,?_⟩
    change normSq (Pi.single 0 1)=1
    simp [normSq, dotProduct_single]
  obtain ⟨v,hv,hm⟩ := (compact_unit n).exists_isMinOn hN hC.continuousOn
  exact ⟨v,hv,fun w hw => hm hw⟩

private theorem lower_from_unit (H : RealLoad n) (E₀ : ℝ)
    (h : ∀ w : State n, normSq w=1 → E₀≤energy H w) (w : State n) :
    E₀*normSq w≤energy H w := by
  by_cases hw : w=0
  · subst w; simp [normSq,energy]
  have hW : 0<normSq w := lt_of_le_of_ne (normSq_nonneg w) (fun h' => hw (normSq_eq_zero.mp h'.symm))
  let t := (Real.sqrt (normSq w))⁻¹
  have hts : t^2=(normSq w)⁻¹ := by unfold t; rw [inv_pow,Real.sq_sqrt hW.le]
  have hu : normSq (t • w)=1 := by rw [normSq_scale,hts,inv_mul_cancel₀ hW.ne']
  have H' := h (t • w) hu
  rw [energy_scale,hts,← div_eq_inv_mul] at H'
  exact (le_div_iff₀ hW).1 H'

private theorem swap_bilin (H : RealLoad n) (hH : Hᵀ=H) (v w : State n) :
    v ⬝ᵥ (H *ᵥ w)=w ⬝ᵥ (H *ᵥ v) := by
  simpa only [hH] using Matrix.dotProduct_transpose_mulVec H v w

private theorem zero_quadratic_stationary (B : RealLoad n) (hB : Bᵀ=B)
    (hQ : ∀ w, 0≤energy B w) (v : State n) (hv : energy B v=0) :
    B *ᵥ v=0 := by
  have hZ (w : State n) : w ⬝ᵥ (B *ᵥ v)=0 := by
    let b := energy B w
    let a := w ⬝ᵥ (B *ᵥ v)
    have he (t : ℝ) : energy B (v+t • w)=(2*a)*t+b*t^2 := by
      unfold energy
      rw [Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,add_dotProduct,add_dotProduct,
        dotProduct_smul,dotProduct_smul,smul_dotProduct,smul_dotProduct,swap_bilin B hB v w]
      simp only [smul_eq_mul]
      change energy B v+t*a+(t*a+t*(t*b))=_
      rw [hv]
      ring
    have hm : IsLocalMin (fun t : ℝ => (2*a)*t+b*t^2) 0 := by
      apply Eventually.of_forall
      intro t
      simpa only [mul_zero,zero_pow (by norm_num : 2≠0),add_zero,← he] using hQ (v+t • w)
    have hh : HasDerivAt (fun t : ℝ => (2*a)*t+b*t^2) (2*a) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (2*a)*t) (2*a) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_mul (2*a)
      have h2 : HasDerivAt (fun t : ℝ => b*t^2) 0 0 := by
        have H := ((hasDerivAt_id (0:ℝ)).pow 2).const_mul b
        change HasDerivAt (fun t : ℝ => b*t^2) (b*((2:ℝ)*(0:ℝ)^(2-1)*1)) 0 at H
        norm_num at H
        exact H
      have H := h1.add h2
      change HasDerivAt (fun t : ℝ => (2*a)*t+b*t^2) (2*a+0) 0 at H
      simpa only [add_zero] using H
    have ha := hm.hasDerivAt_eq_zero hh
    change a=0
    linarith
  have hz := hZ (B *ᵥ v)
  exact normSq_eq_zero.mp hz

/-- Every minimizing vector is an actual eigenvector, not merely a
minimum restricted to a chosen family of preparations. -/
theorem rayleigh_bottom_is_stationary (H : RealLoad n) (hH : Hᵀ=H) (E₀ : ℝ)
    (h : ∀ w, E₀*normSq w≤energy H w) (v : State n)
    (hv : energy H v=E₀*normSq v) : H *ᵥ v=E₀ • v := by
  let B := H - E₀ • (1:RealLoad n)
  have hE (w : State n) : energy B w=energy H w-E₀*normSq w := by
    unfold B energy normSq
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have hS : Bᵀ=B := by simp [B,hH]
  have hQ (w : State n) : 0≤energy B w := by rw [hE]; exact sub_nonneg.2 (h w)
  have hv' : energy B v=0 := by rw [hE,hv,sub_self]
  have HE := zero_quadratic_stationary B hS hQ v hv'
  unfold B at HE
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at HE
  exact sub_eq_zero.mp HE

private theorem eigen_energy (H : RealLoad n) (v : State n) (E₀ : ℝ)
    (h : H *ᵥ v=E₀ • v) : energy H v=E₀*normSq v := by
  unfold energy normSq
  rw [h,dotProduct_smul,smul_eq_mul]

private theorem zero_neighbor (H : RealLoad n) (v : State n) (E₀ : ℝ)
    (hOff : ∀ i j, i≠j → H i j≤0)
    (hAdj : ∀ i j, Adjacent i j → H i j<0)
    (hV : ∀ i, 0≤v i) (hEig : H *ᵥ v=E₀ • v)
    {i j : Fin (n+1)} (hA : Adjacent i j) (hZ : v i=0) : v j=0 := by
  have hRow : (∑ k, H i k*v k)=0 := by
    have he := congrFun hEig i
    simpa only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,hZ,mul_zero] using he
  have hAll (k : Fin (n+1)) : H i k*v k≤0 := by
    by_cases hik : i=k
    · subst k; rw [hZ,mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hOff i k hik) (hV k)
  have hEach := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hAll k)).mp hRow
  exact (mul_eq_zero.mp (hEach j (Finset.mem_univ _))).resolve_left (hAdj i j hA).ne

private theorem zero_propagates (H : RealLoad n) (v : State n) (E₀ : ℝ)
    (hOff : ∀ i j, i≠j → H i j≤0)
    (hAdj : ∀ i j, Adjacent i j → H i j<0)
    (hV : ∀ i, 0≤v i) (hEig : H *ᵥ v=E₀ • v)
    (i : Fin (n+1)) (hi : v i=0) : v=0 := by
  have hAll (k : ℕ) : ∀ hk : k<n+1, v ⟨k,hk⟩=0 ↔ v 0=0 := by
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have hk' : k<n+1 := by omega
      let p : Fin (n+1) := ⟨k,hk'⟩
      let q : Fin (n+1) := ⟨k+1,hk⟩
      have hA : Adjacent p q := Or.inl rfl
      exact ⟨fun hz => (ih hk').1 (zero_neighbor H v E₀ hOff hAdj hV hEig (adjacent_symm hA) hz),
        fun hz => zero_neighbor H v E₀ hOff hAdj hV hEig hA ((ih hk').2 hz)⟩
  have hz0 := (hAll i.val i.isLt).1 hi
  funext k
  exact (hAll k.val k.isLt).2 hz0

/-- A real irreducible Jacobi preparation has positive normalized
stationary ground state and a one-dimensional bottom eigenspace. -/
theorem real_jacobi_bottom (H : RealLoad n) (hH : Hᵀ=H)
    (hOff : ∀ i j, i≠j → H i j≤0) (hAdj : ∀ i j, Adjacent i j → H i j<0) :
    ∃ E₀ : ℝ, ∃ v : State n, normSq v=1 ∧ (∀ i, 0<v i) ∧ H *ᵥ v=E₀ • v ∧
      (∀ w, E₀*normSq w≤energy H w) ∧
      ∀ w : State n, H *ᵥ w=E₀ • w → ∃ t : ℝ, w=t • v := by
  obtain ⟨u,hu,hMin⟩ := least_unit_energy H
  let E₀ := energy H u
  let v := fun i => |u i|
  have hLow (w : State n) : E₀*normSq w≤energy H w := lower_from_unit H E₀ hMin w
  have hv : normSq v=1 := (normSq_abs u).trans hu
  have hE : energy H v=E₀*normSq v := by
    apply le_antisymm _ (hLow v)
    rw [hv,mul_one]
    exact energy_abs_le H u hOff
  have hEig := rayleigh_bottom_is_stationary H hH E₀ hLow v hE
  have hPos (i : Fin (n+1)) : 0<v i := by
    refine lt_of_le_of_ne (abs_nonneg _) (fun hz => ?_)
    have hzero := zero_propagates H v E₀ hOff hAdj (fun _=>abs_nonneg _) hEig i hz.symm
    apply (one_ne_zero : (1:ℝ)≠0)
    rw [← hv,hzero]
    simp [normSq]
  refine ⟨E₀,v,hv,hPos,hEig,hLow,?_⟩
  intro w hw
  let t := w 0/v 0
  let z := w-t • v
  have hz : z 0=0 := by
    unfold z t
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [div_mul_cancel₀ _ (hPos 0).ne',sub_self]
  have hZe : H *ᵥ z=E₀ • z := by
    unfold z
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hw,hEig,smul_sub,smul_comm t E₀]
  let a := fun i => |z i|
  have ha : energy H a=E₀*normSq a := by
    refine le_antisymm ?_ (hLow a)
    exact (energy_abs_le H z hOff).trans (by rw [eigen_energy H z E₀ hZe,normSq_abs])
  have hAe := rayleigh_bottom_is_stationary H hH E₀ hLow a ha
  have haZ : a 0=0 := by simp [a,hz]
  have hA0 := zero_propagates H a E₀ hOff hAdj (fun _=>abs_nonneg _) hAe 0 haZ
  have hZ : z=0 := by
    funext i
    have hx := congrFun hA0 i
    exact abs_eq_zero.mp hx
  exact ⟨t,sub_eq_zero.mp hZ⟩

#print axioms real_jacobi_bottom
end SAQG.Full.Dynamics.DoubleArm
