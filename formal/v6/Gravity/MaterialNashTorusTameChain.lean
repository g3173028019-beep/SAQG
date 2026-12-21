import Gravity.MaterialNashTorusReferenceInverse
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Balanced quantitative chain rule for actual spatial Fréchet
derivatives. Exact partition bookkeeping preserves the total
high-frequency exponent, unlike multiplying independent C^k norms. -/
noncomputable section
open Finset Function Set
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem actual_faa_di_bruno_norm_bound (f : E→F) (g : F→G)
    (F : ContDiff ℝ ∞ f) (G : ContDiff ℝ ∞ g) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤
      ∑ p : OrderedFinpartition k, ‖iteratedFDeriv ℝ p.length g (f x)‖ *
        ∏ j : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize j) f x‖ := by
  have tf := hasFTaylorSeriesUpToOn_univ_iff.2 F.ftaylorSeries
  have tg := hasFTaylorSeriesUpToOn_univ_iff.2 G.ftaylorSeries
  have t := tg.comp tf (mapsTo_univ f univ)
  have Y := t.eq_iteratedFDerivWithin_of_uniqueDiffOn (m:=k) (by simp) uniqueDiffOn_univ
    (Set.mem_univ x)
  rw [iteratedFDerivWithin_univ] at Y
  rw [←Y]
  unfold FormalMultilinearSeries.taylorComp
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun p _=>p.norm_compAlongOrderedFinpartition_le _ _

private theorem partition_degree_sum {k : ℕ} (p : OrderedFinpartition k) :
    (∑ j : Fin p.length,p.partSize j)=k := by
  simpa using (p.sum_sigma_eq_sum (fun _ : Fin k=>(1:ℕ)))

private theorem partition_shifted_degree_sum {k : ℕ} (p : OrderedFinpartition k) :
    Finset.univ.sum (fun j : Fin p.length=>p.partSize j-1)=k-p.length := by
  have HH : (∑ j : Fin p.length, ((p.partSize j-1)+1)) = ∑ j : Fin p.length,p.partSize j :=
    Finset.sum_congr rfl (fun j _=>Nat.sub_add_cancel (p.partSize_pos j))
  have K : Finset.univ.sum (fun j : Fin p.length=>p.partSize j-1) + p.length = k := by
    calc
      _ = ∑ j : Fin p.length, ((p.partSize j-1)+1) := by
        rw [Finset.sum_add_distrib]
        have H1 : (∑ _ : Fin p.length,(1:ℕ))=p.length := by simp
        rw [H1]
      _ = _ := HH.trans (partition_degree_sum p)
  omega

theorem actual_balanced_faa_di_bruno (f : E→F) (g : F→G)
    (F : ContDiff ℝ ∞ f) (G : ContDiff ℝ ∞ g) (k : ℕ) (x : E) (A B Q L : ℝ)
    (A0 : 0≤A) (B1 : 1≤B) (Q1 : 1≤Q) (L1 : 1≤L)
    (Outer : ∀ j≤k, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A*Q^j*L^j)
    (Inner : ∀ j,1≤j→j≤k→‖iteratedFDeriv ℝ j f x‖ ≤ B*Q^j*L^(j-1)) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤
      (Fintype.card (OrderedFinpartition k):ℝ)*A*B^k*Q^(k+k)*L^k := by
  have B0 : 0≤B := zero_le_one.trans B1
  have Q0 : 0≤Q := zero_le_one.trans Q1
  have L0 : 0≤L := zero_le_one.trans L1
  have P (p : OrderedFinpartition k) :
      ‖iteratedFDeriv ℝ p.length g (f x)‖*
        (∏ j : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize j) f x‖) ≤
      A*B^k*Q^(k+k)*L^k := by
    calc
      _ ≤ ((A*Q^p.length)*L^p.length)*
          (∏ j : Fin p.length,(B*Q^p.partSize j)*L^(p.partSize j-1)) :=
        mul_le_mul (Outer _ p.length_le)
          (Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>Inner _ (p.partSize_pos j)
            (p.partSize_le j))) (Finset.prod_nonneg fun _ _=>norm_nonneg _) (by positivity)
      _ = (A*B^p.length)*Q^(p.length+k)*L^k := by
        simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,
          Finset.prod_pow_eq_pow_sum,partition_degree_sum,partition_shifted_degree_sum]
        have N : p.length+(k-p.length)=k := Nat.add_sub_of_le p.length_le
        rw [show L^k = L^p.length*L^(k-p.length) by rw [← pow_add,N],
          show Q^(p.length+k)=Q^p.length*Q^k by rw [pow_add]]
        ring
      _ ≤ _ := by
        have Bk := pow_le_pow_right₀ B1 p.length_le
        have Qk := pow_le_pow_right₀ Q1 (Nat.add_le_add_right p.length_le k)
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left Bk A0) Qk (pow_nonneg Q0 _) (by positivity))
          (pow_nonneg L0 _)
  apply (actual_faa_di_bruno_norm_bound f g F G k x).trans
  calc
    _ ≤ ∑ _ : OrderedFinpartition k, A*B^k*Q^(k+k)*L^k :=
      Finset.sum_le_sum fun p _=>P p
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]; ring

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_faa_di_bruno_norm_bound
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_balanced_faa_di_bruno
