import HypergraphJoints.Multiplicity
import TightJoints.EntropyMultiplicity

namespace HypergraphJoints.Pattern.Configuration
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] {H : Pattern d r} {L : Fin r → Type*}
    [∀i,Fintype (L i)] (C : Configuration K H P L) (p : P)

/-- The colored flat labels in a realizing tuple, with the edge ordering forgotten. -/
def unorderedWitness (T : C.Witness p) : Finset (Σ i,L i) :=
  univ.sigma fun i=>univ.image fun e : H.Class i=>T.val ⟨i,e⟩

omit [∀i,Fintype (L i)] in
theorem mem_unorderedWitness (T : C.Witness p) (i : Fin r) (l : L i) :
    Sigma.mk i l∈C.unorderedWitness p T ↔ ∃e : H.Class i,T.val ⟨i,e⟩=l := by
  simp [unorderedWitness]

/-- The local hypergraph in the entropy-matching definition. -/
def unorderedEdges := univ.image (C.unorderedWitness p)

def forgetOrder (T : C.Witness p) : C.unorderedEdges p :=
  ⟨C.unorderedWitness p T,mem_image_of_mem _ (mem_univ _)⟩

instance : Nonempty (C.unorderedEdges p) := ⟨C.forgetOrder p (Classical.arbitrary _)⟩

theorem forgetOrder_surjective : Function.Surjective (C.forgetOrder p) := by
  intro e
  obtain ⟨T,_,eq⟩ := mem_image.mp e.prop
  exact ⟨T,Subtype.ext eq⟩

private theorem classSize_pos (i : Fin r) : 0<(Fintype.card (H.Class i):ℝ) := by
  haveI := (H.nonempty i).to_subtype
  exact Nat.cast_pos.mpr Fintype.card_pos

variable {w : H.Edge→ℝ} (hw : H.Covers w) {c : ℝ} (hc : 0<c) (const : ∀e,w e=c)

include const in
private theorem uniform_subtotal (i : Fin r) : H.subtotal w i=Fintype.card (H.Class i)*c := by
  simp only [subtotal,const,sum_const,card_univ,nsmul_eq_mul]

include hc const in
private theorem uniform_mass_edge (i : Fin r) (e : H.Class i) :
    (H.edgeLaw hw i).mass e=(Fintype.card (H.Class i):ℝ)⁻¹ := by
  let m : ℝ := Fintype.card (H.Class i)
  have mpos : 0<m := classSize_pos i
  have eq := H.subtotal_mass hw i e
  rw [uniform_subtotal const,const] at eq
  change m*c*_=c at eq
  have one : m*(H.edgeLaw hw i).mass e=1 := by
    apply mul_right_cancel₀ hc.ne'
    calc
      _ = m*c*(H.edgeLaw hw i).mass e := by ring
      _ = _ := by simpa using eq
  change _=m⁻¹
  field_simp [mpos.ne']
  simpa only [mul_comm] using one

include hc const in
private theorem uniform_entropy_edge (i : Fin r) : nats (H.edgeLaw hw i)=log (Fintype.card (H.Class i)) := by
  have pos := classSize_pos (H:=H) i
  simp only [nats,term,uniform_mass_edge hw hc const,log_inv,neg_neg,
    mul_neg,sum_const,card_univ,nsmul_eq_mul]
  field_simp [pos.ne']

omit [∀i,Fintype (L i)] in
private theorem sum_class_indicator (T : C.Witness p) (i : Fin r) (l : L i) (v : ℝ) :
    (∑ e : H.Class i,if T.val ⟨i,e⟩=l then v else 0) =
      if Sigma.mk i l∈C.unorderedWitness p T then v else 0 := by
  by_cases h : Sigma.mk i l∈C.unorderedWitness p T
  · obtain ⟨e,he⟩ := (C.mem_unorderedWitness p T i l).mp h
    rw [if_pos h,←he]
    simp only [(T.property.color_injective H L i).eq_iff,sum_ite_eq',mem_univ,if_true]
  · have none (e : H.Class i) : T.val ⟨i,e⟩≠l := fun he=>h ((C.mem_unorderedWitness p T i l).mpr ⟨e,he⟩)
    simp [none,h]

include hc const in
theorem marginal_forgetOrder (μ : Law (C.Witness p)) (i : Fin r) (l : L i) :
    TightJoints.Multiplicity.marginal (C.unorderedEdges p) (push μ (C.forgetOrder p)).mass ⟨i,l⟩ =
      Fintype.card (H.Class i)*C.marginal hw p μ.mass i l := by
  have inc := push_expect μ (C.forgetOrder p)
    (fun E=>if Sigma.mk i l∈E.val then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,forgetOrder] at inc
  calc
    _ = ∑T : C.Witness p,if Sigma.mk i l∈C.unorderedWitness p T then μ.mass T else 0 := by
      convert inc using 1
      unfold TightJoints.Multiplicity.marginal
      congr
      funext e
      by_cases h : Sigma.mk i l∈e.val <;> simp [h]
    _ = _ := ?_
  rw [marginal,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro T _
  rw [←C.sum_class_indicator p T i l (μ.mass T),mul_sum]
  apply sum_congr rfl
  intro e _
  rw [uniform_mass_edge hw hc const,mul_ite,mul_zero]
  congr 1
  rw [mul_left_comm,mul_inv_cancel₀ (classSize_pos (H:=H) i).ne',mul_one]

include hc const in
theorem logValue_forgetOrder (μ : Law (C.Witness p)) :
    C.logValue hw p μ.mass = c * ∑v,negMulLog
      (TightJoints.Multiplicity.marginal (C.unorderedEdges p) (push μ (C.forgetOrder p)).mass v) := by
  rw [logValue,Fintype.sum_sigma,mul_sum]
  apply sum_congr rfl
  intro i _
  have msum : (∑l,C.marginal hw p μ.mass i l)=1 := by
    simp only [C.marginal_law]
    exact Law.total _
  simp only [C.marginal_forgetOrder p hw hc const,negMulLog_mul,sum_add_distrib,
    ←sum_mul,←mul_sum,msum,one_mul,uniform_subtotal const,uniform_entropy_edge hw hc const]
  simp only [negMulLog_def]
  ring

/-- The multiplicity comparison following Definition 1.13. For equal edge weights
1/(s−1), forgetting the order takes realizing tuples to the edges in the
entropy-matching definition, preserving the optimized objective after rescaling. -/
theorem multiplicity_comparison {s : ℕ} (size : 1<s)
    (eqWeight : ∀ e,w e=((s:ℝ)-1)⁻¹) :
    C.multiplicity hw p = (TightJoints.Multiplicity.entropyMultiplicity (C.unorderedEdges p) s)^
      ((s:ℝ)/((s:ℝ)-1)) := by
  let G := C.unorderedEdges p
  let c := ((s:ℝ)-1)⁻¹
  have sp : (0:ℝ)<s := Nat.cast_pos.mpr (by omega)
  have s1 : (1:ℝ)<s := by exact_mod_cast size
  have cp : 0<c := inv_pos.mpr (sub_pos.mpr s1)
  have rel (μ : Law (C.Witness p)) :
      exp (C.logValue hw p μ.mass) =
        (TightJoints.Multiplicity.value G s (push μ (C.forgetOrder p)).mass)^((s:ℝ)/((s:ℝ)-1)) := by
    rw [C.logValue_forgetOrder p hw cp eqWeight,TightJoints.Multiplicity.value,←exp_mul]
    congr 1
    dsimp [c,G]
    field_simp
  let f := C.forgetOrder p
  let g := Function.surjInv (C.forgetOrder_surjective p)
  have right : Function.RightInverse g f := Function.rightInverse_surjInv _
  let opt : Law G := ⟨TightJoints.Multiplicity.optimal G s,
    (TightJoints.Multiplicity.exists_optimal G s).choose_spec.1.1,
    (TightJoints.Multiplicity.exists_optimal G s).choose_spec.1.2⟩
  have lift : push (push opt g) f=opt := by
    rw [push_comp,show f ∘ g=id from funext right]
    apply Law.ext_mass
    intro v
    rw [push_mass,sum_eq_single v]
    · simp
    · intro x _ ne; exact if_neg ne
    · simp
  let μ := C.optimalLaw hw p
  apply le_antisymm
  · rw [multiplicity,rel]
    exact rpow_le_rpow (exp_pos _).le
      (TightJoints.Multiplicity.value_le G s ⟨(push μ f).nonneg,(push μ f).total⟩)
      (div_nonneg sp.le (sub_pos.mpr s1).le)
  · have lower := exp_le_exp.mpr (C.le_log_multiplicity hw p (push opt g))
    rw [exp_log (C.multiplicity_pos hw p),rel] at lower
    change (TightJoints.Multiplicity.value G s (push (push opt g) f).mass)^_ ≤ _ at lower
    rw [lift] at lower
    exact lower

end
end HypergraphJoints.Pattern.Configuration
