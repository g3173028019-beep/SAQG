import Quantum.Section05TransferVariance
import Quantum.Section05CalibratedComparison

/-! §5.4: the alternate literal spring H²+sP and its own determinant;
compare it at the same H, e, x, a, b to the first-order square, rather
than to the separate matched-static rigid specimen. -/
noncomputable section
open Matrix MeasureTheory Set Filter
open scoped Matrix
namespace SAQG.Quantum.Section05
open SAQG.Full.Dynamics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 1000000

def actualSpringFree (H : Matrix ι ι ℝ) (l : ℝ) : Matrix ι ι ℝ := H^2+l • 1

theorem actual_spring_original_beta (H : Matrix ι ι ℝ) (PH : H.PosDef)
    (e : ι→ℝ) (he : ∑ i,e i^2=1) (l : ℝ) (hl : 0≤l) :
    let S := SpectralPort.fromSupport H PH e he
    contractReference e (actualSpringFree H l)⁻¹=S.beta l := by
  intro S
  let U : Matrix ι ι ℝ := PH.isHermitian.eigenvectorUnitary
  let d := fun i=>S.mass i^2+l
  have UU : U*Uᵀ=1 := by rw [transpose_star_real]; exact Unitary.coe_mul_star_self _
  have UU' : Uᵀ*U=1 := by rw [transpose_star_real]; exact Unitary.coe_star_mul_self _
  have E : Uᵀ*H*U=diagonal S.mass := support_orthonormal_diagonalization H PH
  have HD : Uᵀ*(H*H)*U=diagonal (fun i=>S.mass i^2) := by
    calc
      _ = Uᵀ*H*(U*Uᵀ)*H*U := by rw [UU,Matrix.mul_one,Matrix.mul_assoc Uᵀ H H]
      _ = (Uᵀ*H*U)*(Uᵀ*H*U) := by noncomm_ring
      _ = _ := by simp only [E,Matrix.diagonal_mul_diagonal,pow_two]
  have HQ : Uᵀ*actualSpringFree H l*U=diagonal d := by
    unfold actualSpringFree d
    rw [Matrix.mul_add,Matrix.add_mul,pow_two H,← Matrix.mul_assoc,Matrix.mul_assoc Uᵀ H H] at *
    rw [HD,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,UU',← Matrix.diagonal_one,
      ← Matrix.diagonal_smul,← Matrix.diagonal_add]
    simp only [Pi.smul_def,smul_eq_mul,mul_one]
  have HR : actualSpringFree H l=U*diagonal d*Uᵀ := by
    rw [← HQ]
    symm
    calc
      _ = (U*Uᵀ)*actualSpringFree H l*(U*Uᵀ) := by noncomm_ring
      _ = _ := by rw [UU,Matrix.one_mul,Matrix.mul_one]
  have DD : diagonal d*diagonal (fun i=>(d i)⁻¹)=1 := by
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (show d i≠0 by dsimp [d]; have := S.positive i; positivity)
  have INV : (actualSpringFree H l)⁻¹=U*diagonal (fun i=>(d i)⁻¹)*Uᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [HR]
    calc
      _ = U*diagonal d*(Uᵀ*U)*diagonal (fun i=>(d i)⁻¹)*Uᵀ := by noncomm_ring
      _ = _ := by rw [UU',Matrix.mul_one,Matrix.mul_assoc U (diagonal d),DD,Matrix.mul_one,UU]
  have EC : Uᵀ *ᵥ e=S.column := rfl
  rw [INV,contractReference,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,EC]
  let v := diagonal (fun i=>(d i)⁻¹) *ᵥ S.column
  have J := Matrix.dotProduct_transpose_mulVec Uᵀ e v
  rw [Matrix.transpose_transpose,EC] at J
  change e ⬝ᵥ U *ᵥ v=_
  rw [J]
  unfold SpectralPort.beta dotProduct
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [v]
  rw [Matrix.mulVec_diagonal,add_comm l]
  unfold d SpectralPort.p
  ring

theorem actual_spring_det_lemma (H : Matrix ι ι ℝ) (PH : H.PosDef)
    (e : ι→ℝ) (he : ∑ i,e i^2=1) (l s : ℝ) (hl : 0≤l) :
    let S := SpectralPort.fromSupport H PH e he
    det (actualSpringFree H l+s • vecMulVec e e) =
      (actualSpringFree H l).det*(1+s*S.beta l) := by
  intro S
  let Q := actualSpringFree H l
  have P : Q.PosDef := actual_squared_support_posDef H PH l hl
  have E : replicateCol Unit (fun i=>s*e i)*replicateRow Unit e=s • vecMulVec e e := by
    ext i j
    simp [Matrix.mul_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,mul_assoc]
  have XD := det_add_replicateCol_mul_replicateRow (ι:=Unit) (A:=Q)
    (isUnit_iff_ne_zero.mpr P.det_pos.ne') (fun i=>s*e i) e
  rw [E] at XD
  rw [XD,det_unique (1+replicateRow Unit e*Q⁻¹*replicateCol Unit (fun i=>s*e i))]
  congr 1
  simp only [Matrix.add_apply,Matrix.one_apply_eq]
  congr 1
  rw [Matrix.mul_assoc]
  change ∑ i,e i*(∑ j,Q⁻¹ i j*(s*e j))=s*S.beta l
  have HV : (fun i=>∑ j,Q⁻¹ i j*(s*e j))= s • (Q⁻¹ *ᵥ e) := by
    change Q⁻¹ *ᵥ (s • e)=_
    rw [Matrix.mulVec_smul]
  simp only [congrFun HV,Pi.smul_apply,smul_eq_mul]
  rw [← actual_spring_original_beta H PH e he l hl,contractReference,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
private theorem beta_gapped (S : SpectralPort ι) (l y : ℝ) (hl : 0≤l)
    (hy : 0<y) (hg : ∀ i,y≤S.mass i^2) :
    0<S.beta l ∧ l+y≤(S.beta l)⁻¹ := by
  have p : 0<S.beta l := by
    have H := (actual_port_Cauchy_eq_visible_mass S l hl).1
    exact (by rw [← S.moment_one l hl]; exact S.moment_pos 1 l hl : 0<S.T l).trans_le H
  have q : S.beta l≤(l+y)⁻¹ := by
    unfold SpectralPort.beta
    rw [← one_mul ((l+y)⁻¹),← S.p_unit,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith [hg i])) (S.p_nonneg i)
  exact ⟨p,by simpa only [inv_inv] using inv_anti₀ p q⟩

theorem actual_spring_same_support_strict_work (H : Matrix ι ι ℝ) (PH : H.PosDef)
    (e : ι→ℝ) (he : ∑ i,e i^2=1) (hn : ¬∃ m : ℝ,H *ᵥ e=m • e)
    (x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b) :
    let S := SpectralPort.fromSupport H PH e he
    S.mixedWork x a b <
      ∫ l in Ioi (0:ℝ),Real.log (mixedRatio (S.beta l) x a b) := by
  intro S
  let f := fun l=>(S.T l)⁻¹
  let g := fun l=>(S.beta l)⁻¹
  have hf : Measurable f := by unfold f SpectralPort.T SpectralPort.alpha SpectralPort.beta; fun_prop
  have hg : Measurable g := by unfold g SpectralPort.beta; fun_prop
  have N : Nonempty ι := by
    by_contra! no
    let _ : IsEmpty ι := no
    simp at he
  let _ := N
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i=>S.mass i^2) Finset.univ_nonempty
  let y := S.mass i^2
  have hy : 0<y := sq_pos_of_pos (S.positive i)
  have hxy : 0<y+x := by linarith
  have lower (l : ℝ) (hl : 0<l) : l+y≤g l :=
    (beta_gapped S l y hl.le hy (fun j=>hi j (Finset.mem_univ j))).2
  have upper (l : ℝ) (hl : 0<l) : g l<f l := by
    have E := actual_contact_Cauchy_eq_eigenvector H PH e he l hl.le
    have P : 0<S.T l := by rw [← S.moment_one l hl.le]; exact S.moment_pos 1 l hl.le
    exact (inv_lt_inv₀ (P.trans_le E.1) P).mpr (lt_of_le_of_ne E.1 (hn ∘ E.2.mp))
  have E := physical_log_is_exposure f hf a b y x hy hxy ha.le hb.le
    (fun l hl=>(lower l hl).trans (upper l hl).le)
  have E' := physical_log_is_exposure g hg a b y x hy hxy ha.le hb.le lower
  simp only [f,inv_inv] at E
  simp only [g,inv_inv] at E'
  unfold SpectralPort.mixedWork
  rw [E,E']
  let μ := physicalExposure a b
  have F := exposure_moment_integrable f hf a b y x hxy 2 (by decide)
    (fun l hl=>(lower l hl).trans (upper l hl).le)
  have G := exposure_moment_integrable g hg a b y x hxy 2 (by decide) lower
  have P : ∀ᵐ q ∂μ, exposureMomentKernel f 2 x q<exposureMomentKernel g 2 x q := by
    have hQ : ∀ᵐ q : Exposure3 ∂μ, q.1.1∈Ioc 0 a ∧ q.1.2∈Ioc 0 b ∧ q.2∈Ioi 0 := by
      dsimp [μ,physicalExposure,exposureMeasure]
      rw [Measure.prod_restrict,Measure.prod_restrict]
      have M : MeasurableSet ((Ioc (0:ℝ) a ×ˢ Ioc (0:ℝ) b) ×ˢ Ioi (0:ℝ)) :=
        (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioi
      have T := ae_restrict_mem (μ:=((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
        (volume : Measure ℝ)) M
      exact T.mono fun q hq=>⟨hq.1.1,hq.1.2,hq.2⟩
    filter_upwards [hQ] with q hq
    have h0 : 0<g q.2+(x+q.1.1+q.1.2) := by
      linarith [lower q.2 hq.2.2,hq.1.1,hq.2.1.1,show 0<q.2 from hq.2.2]
    have J := inverse_gap_kernel_decreases (g q.2) (f q.2) (x+q.1.1+q.1.2)
      2 (by decide) h0 (upper q.2 hq.2.2)
    simpa only [exposureMomentKernel,← add_assoc] using J
  have MP : 0<μ univ := by
    dsimp [μ,physicalExposure,exposureMeasure]
    rw [← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod]
    simp only [Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioi,sub_zero]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr ha).ne'
      (ENNReal.ofReal_pos.mpr hb).ne') ENNReal.top_ne_zero)
  let W := exposureMomentKernel g 2 x - exposureMomentKernel f 2 x
  have pos : ∀ᵐ q ∂μ,0<W q := P.mono fun q hq=>sub_pos.mpr hq
  have supp : Function.support W =ᵐ[μ] (univ : Set Exposure3) :=
    pos.mono fun q hq=>by simp [Function.mem_support,hq.ne']
  have HH := (integral_pos_iff_support_of_nonneg_ae (pos.mono fun _ hq=>hq.le) (G.sub F)).2
    (by rw [measure_congr supp]; exact MP)
  change 0<∫ q,W q ∂μ at HH
  unfold W at HH
  change 0<∫ q,exposureMomentKernel g 2 x q-exposureMomentKernel f 2 x q ∂μ at HH
  rw [integral_sub (μ:=μ) G F] at HH
  exact sub_pos.mp HH

#print axioms actual_spring_original_beta
#print axioms actual_spring_det_lemma
#print axioms actual_spring_same_support_strict_work
end SAQG.Quantum.Section05
