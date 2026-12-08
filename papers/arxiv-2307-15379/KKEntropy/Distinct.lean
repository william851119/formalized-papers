import KKEntropy.Forbidding

namespace KKEntropy.Distinct
open Finset

/-- Example 4.2. A forbidden extension repeats an element already in the multiset. -/
def system (V : Type*) [DecidableEq V] (d : ℕ) : Forbidding V d id where
  good := Multiset.Nodup
  bad := Multiset.toFinset
  zero_good := Multiset.nodup_zero
  c_zero := rfl
  c_mono h _ := h
  hereditary _ h := (Multiset.nodup_cons.mp h).2
  mem_bad _ good := by simp [Multiset.nodup_cons,good]
  card_bad _ good := Multiset.toFinset_card_of_nodup good

theorem compatible {V : Type*} [DecidableEq V] (d : ℕ) (S : Finset V) :
    (system V d).Compatible S := fun _ _ _ sub _ h => sub _ (Multiset.mem_toFinset.mp h)

end KKEntropy.Distinct
