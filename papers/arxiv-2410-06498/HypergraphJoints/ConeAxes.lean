import HypergraphJoints.ConeConfiguration
import HypergraphJoints.ConeCover

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ} (H : Finset (Finset (Fin d)))

private def index := (Fintype.equivFinOfCardEq (Fintype.card_coe (H.erase ∅))).symm
def axes (proper : univ∉H) : Axis.Axes d (H.erase ∅).card where
  coords i := (index H i).val
  pos i := nonempty_iff_ne_empty.mpr (ne_of_mem_erase (index H i).property)
  proper i := by
    have ne : (index H i).val≠univ := by
      intro eq
      exact proper (eq ▸ mem_of_mem_erase (index H i).property)
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,ne⟩)

theorem edgeSet_axes (proper : univ∉H) : edgeSet (axes H proper)=H.erase ∅ := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact (index H i).property
  · intro he
    let v : H.erase ∅ := ⟨e,he⟩
    obtain ⟨i,hi⟩:=(index H).surjective v
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

def extension (w : H→ℝ) (e : Finset (Fin d)) : ℝ := if he:e∈H then w ⟨e,he⟩ else 0
def properWeight (w : H→ℝ) (i : Fin (H.erase ∅).card) := extension H w (index H i).val

private theorem sum_index (f : Finset (Fin d)→ℝ) :
    ∑i,f (index H i).val=∑e∈H.erase ∅,f e := by
  exact ((index H).sum_comp (fun i=>f i.val)).trans ((H.erase ∅).sum_coe_sort f)

theorem axis_cover (proper : univ∉H) {w : H→ℝ} (hw : Cover H w) :
    (axes H proper).pattern.Covers ((axes H proper).weights (properWeight H w)) := by
  apply Axis.Axes.covers
  · intro i
    simp only [properWeight,extension,dif_pos (mem_of_mem_erase (index H i).property)]
    exact hw.nonneg _
  · intro j
    have h := hw.cover j
    have eq : ∑i,(if j∈(axes H proper).coords i then properWeight H w i else 0)=
        ∑e∈H,if j∈e then extension H w e else 0 := by
      change (∑i,if j∈(index H i).val then extension H w (index H i).val else 0)=_
      rw [sum_index H (fun e=>if j∈e then extension H w e else 0)]
      by_cases he : ∅∈H
      · have split := H.sum_erase_add (fun e=>if j∈e then extension H w e else 0) he
        simpa using split
      · rw [erase_eq_of_notMem he]
    rw [eq,←Finset.sum_coe_sort]
    simpa only [extension,dif_pos (Subtype.property _)] using h

theorem properWeight_sum {w : H→ℝ} (hw : Cover H w) : ∑i,properWeight H w i≤∑e,w e := by
  change (∑i,extension H w (index H i).val)≤_
  rw [sum_index]
  have h := sum_le_sum_of_subset_of_nonneg (s:=H.erase ∅) (t:=H) (f:=extension H w)
    (erase_subset ..) (fun e he _ => by simpa only [extension,dif_pos he] using hw.nonneg ⟨e,he⟩)
  rw [←H.sum_coe_sort] at h
  simpa only [extension,dif_pos (Subtype.property _)] using h

theorem one_le_total_cover {w : H→ℝ} (hw : Cover H w) (hd : 0<d) : 1≤∑e,w e := by
  apply (hw.cover ⟨0,hd⟩).trans
  apply sum_le_sum
  intro e _
  split <;> first | exact le_rfl | exact hw.nonneg _

end
end HypergraphJoints.Cone
