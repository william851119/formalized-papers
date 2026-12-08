import BoxDichotomy.SweepRanges
import Mathlib.Order.Interval.Finset.Nat

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (site : ℕ→Fin n)

def events (R : Finset (Fin n)) (s k : ℕ) := (Ico s k).filter (fun i=>site i∈R)

def spent (R : Finset (Fin n)) (s k : ℕ) := (events site R s k).card

theorem spent_self (R : Finset (Fin n)) (k : ℕ) : spent site R k k=0 := by simp [spent,events]

theorem spent_succ (R : Finset (Fin n)) {s k : ℕ} (prior : s≤k) :
    spent site R s (k+1)=spent site R s k + if site k∈R then 1 else 0 := by
  simp only [spent,events,Nat.Ico_succ_right_eq_insert_Ico prior,filter_insert]
  split <;> simp [mem_Ico]

theorem spent_mono (R : Finset (Fin n)) {s k u : ℕ} (le : k≤u) :
    spent site R s k ≤ spent site R s u :=
  card_le_card (fun x hx=>by simpa [events] using
    (show (s≤x ∧ x<u) ∧ site x∈R from by simp [events] at hx; exact ⟨⟨hx.1.1,lt_of_lt_of_le hx.1.2 le⟩,hx.2⟩))

variable {A : ℕ→Finset (Fin n)} {T : ℕ}

/-- A label absent from the list of local updates keeps its original membership. -/
theorem stable {s k : ℕ} (sk : s≤k) (endTime : k≤T)
    (update : ∀ i<T,∀ v,v≠site i → (v∈A (i+1) ↔ v∈A i))
    {v : Fin n} (R : Finset (Fin n)) (inR : v∈R) (omitSite : v∉(events site R s k).image site) :
    v∈A k ↔ v∈A s := by
  induction k,sk using Nat.le_induction with
  | base => rfl
  | succ k sk ih =>
    have different : v≠site k := by
      rintro rfl
      exact omitSite (mem_image.mpr ⟨k,by simp [events,sk,inR],rfl⟩)
    have prior : v∉(events site R s k).image site := by
      rintro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      apply omitSite
      apply mem_image_of_mem
      simp only [events,mem_filter,mem_Ico] at hj ⊢
      exact ⟨⟨hj.1.1,by omega⟩,hj.2⟩
    exact (update k (by omega) v different).trans (ih (by omega) prior)

theorem load_control {s k : ℕ} (sk : s≤k) (endTime : k≤T)
    (update : ∀ i<T,∀ v,v≠site i → (v∈A (i+1) ↔ v∈A i))
    (R : Finset (Fin n)) :
    (R∩A k).card ≤ (R∩A s).card + spent site R s k ∧
    (R∩A s).card ≤ (R∩A k).card + spent site R s k := by
  let E := (events site R s k).image site
  have cap : E.card≤spent site R s k := card_image_le
  have eq : (R∩A k) \ E=(R∩A s) \ E := by
    ext v
    simp only [mem_sdiff,mem_inter]
    by_cases inside : v∈R <;> by_cases far : v∈E <;> simp [inside,far]
    exact stable site sk endTime update R inside far
  have one := card_le_card_sdiff_add_card (s:=R∩A k) (t:=E)
  have two := card_le_card_sdiff_add_card (s:=R∩A s) (t:=E)
  have x := card_le_card (sdiff_subset (s:=R∩A k) (t:=E))
  have y := card_le_card (sdiff_subset (s:=R∩A s) (t:=E))
  have both := congrArg card eq
  omega

end
end BoxDichotomy.Sweep
