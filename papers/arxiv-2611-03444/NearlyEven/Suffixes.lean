import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset

namespace NearlyEven.Scan
open Finset
open scoped Classical symmDiff
noncomputable section
variable {V : Type*} [LinearOrder V]

def suffixes (A : Finset V) := insert ∅ (A.image (fun v=>A.filter (v≤·)))
def errors (A : Finset V) (h : ℕ) := A.powerset.filter (fun T=>T.card≤h)
def family (A : Finset V) (t : ℕ) :=
  (suffixes A ×ˢ errors A (2*t)).image (fun se=>se.1 ∆ se.2)

theorem mem_family {A R : Finset V} {t : ℕ} :
    R∈family A t ↔ R⊆A ∧ ∃S∈suffixes A,(R ∆ S).card≤2*t := by
  have sub {S : Finset V} (h : S∈suffixes A) : S⊆A := by
    rcases mem_insert.mp h with rfl|mem
    · exact empty_subset _
    · obtain ⟨v,_,rfl⟩ := mem_image.mp mem
      exact filter_subset ..
  constructor
  · intro h; obtain ⟨⟨S,E⟩,both,rfl⟩ := mem_image.mp h
    obtain ⟨hs,he⟩ := mem_product.mp both
    have es := mem_powerset.mp (mem_filter.mp he).1
    refine ⟨fun v hv=>?_,S,hs,?_⟩
    · have step := mem_symmDiff.mp hv
      exact step.elim (fun h=>sub hs h.1) (fun h=>es h.1)
    · simpa [symmDiff_comm S E,symmDiff_assoc] using (mem_filter.mp he).2
  · rintro ⟨ra,S,hs,near⟩
    refine mem_image.mpr ⟨(S,R ∆ S),mem_product.mpr ⟨hs,mem_filter.mpr ⟨mem_powerset.mpr ?_,near⟩⟩,?_⟩
    · intro x hx
      exact (mem_symmDiff.mp hx).elim (fun h=>ra h.1) (fun h=>sub hs h.1)
    · simp [symmDiff_comm R S]

theorem errors_card (A : Finset V) (h : ℕ) : (errors A h).card≤(A.card+1)^h := by
  induction h with
  | zero =>
    have sub : errors A 0⊆{∅} := by
      intro T h; simpa using (mem_filter.mp h).2
    simpa using card_le_card sub
  | succ h ih =>
    let f (p : Option V×Finset V) := p.1.elim p.2 (fun v=>insert v p.2)
    have cover : errors A (h+1)⊆(insertNone A ×ˢ errors A h).image f := by
      intro T ht
      obtain ⟨sub,sz⟩ := mem_filter.mp ht
      by_cases small : T.card≤h
      · exact mem_image.mpr ⟨(none,T),mem_product.mpr ⟨none_mem_insertNone,mem_filter.mpr ⟨sub,small⟩⟩,rfl⟩
      · obtain ⟨v,mem⟩ := card_pos.mp (by omega : 0<T.card)
        have erase : T.erase v∈errors A h := mem_filter.mpr
          ⟨mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp sub)),by rw [card_erase_of_mem mem]; omega⟩
        exact mem_image.mpr ⟨(some v,T.erase v),mem_product.mpr ⟨some_mem_insertNone.mpr (mem_powerset.mp sub mem),erase⟩,insert_erase mem⟩
    apply (card_le_card cover).trans (card_image_le.trans ?_)
    rw [card_product,card_insertNone,pow_succ']; exact Nat.mul_le_mul_left _ ih

theorem lemma2_4 (A : Finset V) (t : ℕ) : (family A t).card≤(A.card+1)^(2*t+1) := by
  have bound : (suffixes A).card≤A.card+1 := (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)
  unfold family
  exact card_image_le.trans (by rw [card_product,pow_succ']; exact Nat.mul_le_mul bound (errors_card ..))

end
end NearlyEven.Scan
