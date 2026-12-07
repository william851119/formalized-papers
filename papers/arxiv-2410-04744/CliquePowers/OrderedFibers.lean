import CliquePowers.Ordered
import CliquePowers.EntropyBounds

namespace CliquePowers.Ordered
open Finset Real Entropy
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {A : Finset (Finset V)}

theorem all_size {n : ℕ} (u : all V n) : u.1.val.card=n := (mem_powersetCard.mp u.1.property).2

/-- Prefix support bound used for the Lovász inequality in a link. -/
theorem prefix_card_le (ne : Nonempty (Ordered A t)) (r : ℕ) (hr : r≤t) (E : Finset (Finset V))
    (closed : ∀ S∈A,S.powersetCard r⊆E) :
    (∏ i : Fin r,size ne (Fin.castLE hr i)) ≤ (r.factorial:ℝ)*E.card := by
  classical
  let D := E.filter (fun S => S.card=r)
  have sub : D⊆(univ : Finset V).powersetCard r :=
    fun S h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩
  let X (w : Ordered A t) := segment w 0 r (by omega)
  let P := push (law ne) X
  have support_sub : support P ⊆ univ.map (liftFamily (t:=r) sub) := by
    intro x hx
    obtain ⟨w,rfl,_⟩ := (push_mass_pos_iff ..).mp ((mem_support P x).mp hx)
    apply (liftFamily_mem sub _).mpr
    exact mem_filter.mpr ⟨closed _ w.1.property (mem_powersetCard.mpr
      ⟨segment_subset ..,all_size _⟩),all_size _⟩
  have count := card_le_card support_sub
  rw [card_map,card_univ,card (fun S h => (mem_filter.mp h).2)] at count
  have num : (support P).card≤r.factorial*E.card :=
    count.trans (Nat.mul_le_mul_left _ (filter_subset _ _ |> card_le_card))
  have pos : (0:ℝ)<(support P).card := Nat.cast_pos.mpr (card_pos.mpr (support_nonempty P))
  have cap := exp_le_exp.mpr (support_bound P).1
  rw [exp_log pos] at cap
  rw [size_product_prefix,prefix_segment ne r hr]
  exact cap.trans (by exact_mod_cast num)

/-- The possible unordered completions of the fixed prefix inside an r-edge. -/
def completionSets (H : Finset (Finset V)) (S : Finset V) (m : ℕ) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard m).filter fun T => Disjoint S T ∧ S∪T∈H

private theorem completion_bound (H : Finset (Finset V)) (S : Finset V) (m : ℕ) :
    (completionSets H S m).card ≤ codegree H S := by
  classical
  apply Finset.card_le_card_of_injOn (fun T => S∪T)
  · intro T h
    exact mem_filter.mpr ⟨(mem_filter.mp h).2.2,subset_union_left⟩
  · intro T hT U hU eq
    have diff := congrArg (· \ S) eq
    simpa only [union_sdiff_cancel_left (mem_filter.mp hT).2.1,
      union_sdiff_cancel_left (mem_filter.mp hU).2.1] using diff

def completions (H : Finset (Finset V)) {j m : ℕ} (S : all V j) : Finset (all V m) := by
  classical
  exact univ.map (liftFamily (filter_subset _ _ : completionSets H S.1.val m ⊆ _))

theorem completions_card (H : Finset (Finset V)) {j m : ℕ} (S : all V j) :
    (completions (m:=m) H S).card ≤ m.factorial*codegree H S.1.val := by
  classical
  have hu : Uniform (completionSets H S.1.val m) m := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  simp only [completions,card_map,card_univ]
  change Fintype.card (Ordered (completionSets H S.1.val m) m) ≤ _
  rw [card hu]
  exact Nat.mul_le_mul_left m.factorial (completion_bound H S.1.val m)

theorem segments_possible {H : Finset (Finset V)} {j r : ℕ} (hj : j≤r) (hr : r≤t)
    (w : Ordered (hyperCliques H r t) t) :
    segment w j (r-j) (by omega) ∈ completions H (segment w 0 j (by omega)) := by
  classical
  let S := segment w 0 j (by omega)
  let T := segment w j (r-j) (by omega)
  have dis : Disjoint S.1.val T.1.val := segments_disjoint w hj hr
  have edge : S.1.val∪T.1.val∈H := by
    apply (mem_filter.mp w.1.property).2
    exact mem_powersetCard.mpr ⟨union_subset (segment_subset ..) (segment_subset ..),
      by rw [card_union_of_disjoint dis,all_size,all_size]; omega⟩
  apply (liftFamily_mem _ _).mpr
  exact mem_filter.mpr ⟨T.1.property,dis,edge⟩

theorem hyper_uniform (H : Finset (Finset V)) (r t : ℕ) : Uniform (hyperCliques H r t) t :=
  fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2

end
end CliquePowers.Ordered
