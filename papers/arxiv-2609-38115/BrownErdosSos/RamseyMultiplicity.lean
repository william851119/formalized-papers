import BrownErdosSos.RamseyRepresentatives
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BrownErdosSos.Ramsey
open Finset
open scoped Classical
noncomputable section
variable {X V : Type*}

/-- At most k−1 of the labelled members can lie over any collection of at
most ceil(k/2) supports. -/
theorem few_supports {S : Finset X} {F : X→Finset V} {r k : ℕ}
    (uniform : ∀x∈S,(F x).card=2*r) (ok : LabelFree S F (parameter r k) k)
    (J : Graph V) (used : J⊆S.image F) (small : J.card≤(k+1)/2) :
    (S.filter fun x=>F x∈J).card<k := by
  classical
  by_contra! enough
  obtain ⟨L,sub,hc⟩ := exists_subset_card_eq enough
  have lower := ok L (sub.trans (filter_subset ..)) hc
  have inc : L.biUnion F ⊆ vertices J := by
    intro z hz
    obtain ⟨x,hx,mem⟩ := mem_biUnion.mp hz
    exact mem_vertices.mpr ⟨F x,(mem_filter.mp (sub hx)).2,mem⟩
  have sizes (e) (he : e∈J) : e.card=2*r := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (used he)
    exact uniform x hx
  have estimate : (vertices J).card≤J.card*(2*r) :=
    (card_biUnion_le (s:=J) (t:=id)).trans_eq (sum_const_nat sizes)
  have doubled : J.card*2≤k+1 := by omega
  have last := Nat.mul_le_mul_right r doubled
  have lim : J.card*(2*r)≤parameter r k := by
    simpa [parameter,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using last
  exact lower.not_ge ((card_le_card inc).trans (estimate.trans lim))

/-- Passing from labelled copies to their distinct supports loses at most k−2 edges. -/
theorem discard_bound {S : Finset X} {F : X→Finset V} {r k : ℕ} (hk : 2≤k)
    (uniform : ∀x∈S,(F x).card=2*r) (ok : LabelFree S F (parameter r k) k) :
    S.card≤(S.image F).card+(k-2) := by
  classical
  obtain ⟨R,sub,all,inj⟩ := select_preimages S F (J:=S.image F) Subset.rfl
  have same := card_image_of_injOn inj
  rw [all] at same
  let E := S\R
  let J := E.image F
  have es : E⊆S := sdiff_subset
  have js : J⊆S.image F := image_subset_image es
  have many (D : Graph V) (dj : D⊆J) :
      2*D.card≤(S.filter fun x=>F x∈D).card := by
    have each (j) (hj : j∈D) : 2≤(S.filter fun x=>F x=j).card := by
      obtain ⟨a,ae,ac⟩ := mem_image.mp (dj hj)
      have jr : j∈R.image F := all ▸ js (dj hj)
      obtain ⟨b,br,bc⟩ := mem_image.mp jr
      have diff : a≠b := fun eq=>(mem_sdiff.mp ae).2 (eq ▸ br)
      have pair : ({a,b} : Finset X)⊆S.filter fun x=>F x=j := by
        simpa only [insert_subset_iff,singleton_subset_iff] using
          And.intro (mem_filter.mpr ⟨es ae,ac⟩) (mem_filter.mpr ⟨sub br,bc⟩)
      simpa [diff] using card_le_card pair
    calc
      2*D.card = ∑ _j∈D,2 := by simp [Nat.mul_comm]
      _ ≤ _ := (sum_le_sum each).trans_eq (sum_card_fiberwise_eq_card_filter S D F)
  have small : J.card<(k+1)/2 := by
    by_contra! large
    obtain ⟨D,dj,dc⟩ := exists_subset_card_eq large
    have lo := many D dj
    have hi := few_supports uniform ok D (dj.trans js) dc.le
    omega
  have size : E.card≤k-2 := by
    by_cases empty : E.Nonempty
    · obtain ⟨a,ae⟩ := empty
      have aj : F a∈J := mem_image_of_mem F ae
      have ar : F a∈R.image F := all ▸ js aj
      obtain ⟨b,br,bc⟩ := mem_image.mp ar
      have hb : b∉E := fun h=>(mem_sdiff.mp h).2 br
      have subset : insert b E⊆ S.filter fun x=>F x∈J := by
        apply insert_subset
        · exact mem_filter.mpr ⟨sub br,bc ▸ aj⟩
        · exact fun x hx=>mem_filter.mpr ⟨es hx,mem_image_of_mem F hx⟩
      have lo := card_le_card subset
      rw [card_insert_of_notMem hb] at lo
      have hi := few_supports uniform ok J js small.le
      omega
    · rw [not_nonempty_iff_eq_empty.mp empty,card_empty]
      exact Nat.zero_le _
  have ec : E.card=S.card-R.card := card_sdiff_of_subset sub
  omega

end
end BrownErdosSos.Ramsey
