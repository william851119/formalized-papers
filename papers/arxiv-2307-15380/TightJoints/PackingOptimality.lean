import TightJoints.PackingArrangement
import TightJoints.PackingLimit
import TightJoints.VarietyMultiplicity

namespace TightJoints.Extremizer
open SetTheory Projected Multiplicity Varieties Finset Filter
open scoped Classical
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ} {V K : Type*} [Fintype V] [Field K]
    {t : V ↪ K} (N : Nodes t (dimension k m)) (hd : 0<dimension k m) (hk : ∀i,k i≤dimension k m)

def color (l : Label (V:=V) k m) : Fin r := l.1.1

theorem edge_color {T : Finset V} (σ : Position k m ≃ ↥T) (i : Fin r) :
    ((edge k m T σ).filter (fun l => color l=i)).card=m i := by
  let f (j : Fin (m i)) := labelAt k m T σ ⟨i,j⟩
  have same : (edge k m T σ).filter (fun l => color l=i)=univ.image f := by
    ext l
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp h).1
      obtain ⟨b,j⟩ := a
      obtain rfl : b=i := (mem_filter.mp h).2
      exact mem_image_of_mem _ (mem_univ j)
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ (⟨i,j⟩ : Slot m)),rfl⟩
  rw [same,card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b eq
  have n : (⟨i,a⟩ : Slot m)=⟨i,b⟩ := congrArg Sigma.fst eq
  simpa using n

theorem degree_count (i : Fin r) :
    degreeSum (variety N hd hk) color i=classDegree (dimension k m) (k i) (m i) (Fintype.card V) := by
  rw [degreeSum,sum_filter]
  simp only [variety_degree,Fintype.sum_sigma,color]
  rw [sum_eq_single i]
  · simp [Copies,Faces,classDegree,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  · intro j _ ne
    simp [ne]
  · simp

theorem factorial_packing [Nonempty (Slot m)] (T : Faces V (dimension k m)) :
    (dimension k m).factorial≤packingNumber (edgesAt (variety N hd hk) color m (point N T.val)) := by
  apply factorial_le_packing k m T.val (mem_powersetCard.mp T.property).2
  intro σ
  exact (mem_edgesAt ..).mpr ⟨edge_joint N hd hk σ,edge_color σ⟩

private theorem actual_lower (C : ℝ) (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i)
    (bound : MultiplicityAdmissible k m false C) (M : ℕ) :
    (M.choose (dimension k m):ℝ)*jointWeight (order m) (dimension k m).factorial ≤
    C*(∏i,(classDegree (dimension k m) (k i) (m i) M:ℝ)^(m i))^(((order m:ℝ)-1)⁻¹) := by
  let V := Fin M
  let d := dimension k m
  let s := order m
  have slots : Fintype.card (Slot m)=s := by simp [Slot,Fintype.card_sigma,s,order]
  haveI : Nonempty (Slot m) := Fintype.card_pos_iff.mp (slots ▸ (by omega : 0<s))
  have kd (i) : k i≤d := (Nat.le_mul_of_pos_right _ (mp i)).trans
    (single_le_sum (f:=fun j=>k j*m j) (fun _ _=>Nat.zero_le _) (mem_univ i))
  have dp : 0<d := (kp (Classical.arbitrary (Slot m)).1).trans_le (kd _)
  let ns := nodes (V:=V) (d:=d) (Fin.valEmbedding.trans (Infinite.natEmbedding ℚ))
  let N := ns.2
  let W := variety (k:=k) (m:=m) N dp kd
  let p (T : Faces V d) := point N T.val
  let G (T : Faces V d) := edgesAt W color m (p T)
  have pack (T : Faces V d) : d.factorial≤packingNumber (G T) := factorial_packing N dp kd T
  have live (T : Faces V d) : Nonempty (G T) := by
    let σ := Fintype.equivOfCardEq (α:=Position k m) (β:=↥T.val)
      ((position_card k m).trans (by rw [Fintype.card_coe,(mem_powersetCard.mp T.property).2]))
    exact ⟨⟨edge k m T.val σ,(mem_edgesAt ..).mpr ⟨edge_joint N dp kd σ,edge_color σ⟩⟩⟩
  have upper := bound.2 ℚ (Faces V d) (Label (V:=V) k m) p
    ((point_injective N dp).comp Subtype.val_injective) W color (fun _=>rfl) live
  have lower (T : Faces V d) : jointWeight s d.factorial ≤ jointWeight s (packingNumber (G T)) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (pack T))
    have h : (1:ℝ)<s := by exact_mod_cast large
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le)
  have add := (sum_le_sum (s:=univ) (fun T _=>lower T)).trans upper
  simpa only [Bool.false_eq_true,if_false,G,W,degree_count,Faces,V,d,s,card_univ,Fintype.card_coe,
    card_powersetCard,Fintype.card_fin,sum_const,nsmul_eq_mul] using add

/-- The sharpness direction of Theorems 6.3 and 6.6, using actual rational
affine varieties for every size of the hyperplane arrangement. -/
theorem constant_optimal {C : ℝ} (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i)
    (entropy : Bool) (bound : MultiplicityAdmissible k m entropy C) :
    sharpConstant (dimension k m) (order m) k m ≤ C := by
  have packing : MultiplicityAdmissible k m false C := by
    cases entropy
    · exact bound
    · exact packing_of_entropy large bound
  exact sharp_of_eventual_bound k m large mp (Eventually.of_forall (actual_lower C large kp mp packing))

end
end TightJoints.Extremizer
