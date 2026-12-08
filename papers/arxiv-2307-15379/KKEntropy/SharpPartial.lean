import KKEntropy.ProjectedLines
import CliquePowers.Parameter
import CliquePowers.GraphOptimum

namespace KKEntropy.Questions
open Finset CliquePowers
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {A H : Finset (Finset V)} {k d : ℕ}

/-- The two selected facets uniquely recover the original set by their union. -/
theorem partial_two_count (ua : ∀ D∈A,D.card=k+2) (uh : ∀ E∈H,E.card=k+1)
    (inc : PartialShadow A H 2) : A.card≤H.card.choose 2 := by
  obtain ⟨M,g⟩ := partial_marking (k:=k) (d:=2) (by decide) ua (fun E h => by rw [uh E h]; omega) inc
  let pair (D : A) := (M.mark D).image D.val.erase
  have reconstruct (D : A) : (pair D).biUnion id=D.val := by
    ext x
    constructor
    · intro h
      obtain ⟨_,E,mem⟩ := mem_biUnion.mp h
      obtain ⟨v,_,rfl⟩ := mem_image.mp E
      exact (mem_erase.mp mem).2
    · intro hx
      have ex : ∃ v∈M.mark D,v≠x := by
        by_contra! h
        have small := card_le_card (show M.mark D⊆{x} from fun v hv => mem_singleton.mpr (h v hv))
        rw [M.marked,card_singleton] at small; omega
      obtain ⟨v,hv,ne⟩ := ex
      exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨v,hv,rfl⟩,mem_erase.mpr ⟨ne.symm,hx⟩⟩
  rw [←Fintype.card_coe A,←card_powersetCard,←Fintype.card_coe (H.powersetCard 2)]
  apply Fintype.card_le_of_injective (β:=↥(H.powersetCard 2))
    (fun D : A => ⟨pair D,mem_powersetCard.mpr ⟨?_,?_⟩⟩)
  · intro D E h
    exact Subtype.ext ((reconstruct D).symm.trans
      ((congrArg (fun p : ↥(H.powersetCard 2) => p.val.biUnion id) h).trans (reconstruct E)))
  · intro X h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact g _ _ hv
  · dsimp only [pair]
    rw [card_image_of_injOn ((D.val.erase_injOn).mono (M.sub D)),M.marked]

/-- Sharp partial-shadow bound in the elementary one- and two-facet cases. -/
theorem partial_small (hd : 0<d) (small : d≤2) (ua : ∀ D∈A,D.card=k+d)
    (uh : ∀ E∈H,E.card=k+d-1) (inc : PartialShadow A H d) (ne : A.Nonempty)
    (x : ℝ) (hx : (d:ℝ)≤x) (count : (A.card:ℝ)=realChoose x d) :
    realChoose x (d-1)≤(H.card:ℝ) := by
  obtain ⟨D,hD⟩ := ne
  have hH := (inc D hD).trans (card_filter_le ..)
  rcases (show d=1 ∨ d=2 by omega) with rfl | rfl
  · simpa [realChoose,falling] using (Nat.cast_le (α:=ℝ)).mpr hH
  · have h2 := partial_two_count ua (fun E h => by simpa using uh E h) inc
    have bound : realChoose x 2 ≤ realChoose (H.card:ℝ) 2 := by
      rw [realChoose_natCast,←count]; exact_mod_cast h2
    have le : x≤(H.card:ℝ) := by
      by_contra! bad
      have cmp := realChoose_strictMono 2 (by decide)
        (by change (2:ℝ)-1<H.card; norm_num; exact_mod_cast (by omega : 1<H.card))
        (by change (2:ℝ)-1<x; push_cast at hx; linarith) bad
      linarith only [bound,cmp]
    simpa using le

/-- Theorem 5.4 obtains the sharp bound for d=r−k≥3 from the sharp line-joints
theorem in dimension d, applied to the concrete projected configuration. -/
theorem theorem5_4_of_sharp_lines [Fintype V] (hd : 0<d) (ua : ∀ D∈A,D.card=k+d)
    (uh : ∀ E∈H,E.card=k+d-1) (inc : PartialShadow A H d) (ne : A.Nonempty)
    (x : ℝ) (hx : (d:ℝ)≤x) (count : (A.card:ℝ)=realChoose x d)
    (sharp : 3≤d → Joints.Configuration ℝ A H d → realChoose x (d-1)≤(H.card:ℝ)) :
    realChoose x (d-1)≤(H.card:ℝ) := by
  by_cases high : 3≤d
  · obtain ⟨M,good⟩ := partial_marking hd ua uh inc
    exact sharp high (projectedConfiguration hd M good)
  · exact partial_small hd (by omega) ua uh inc ne x hx count

end
end KKEntropy.Questions
