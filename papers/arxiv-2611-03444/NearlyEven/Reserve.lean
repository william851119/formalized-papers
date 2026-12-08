import NearlyEven.Basic

namespace NearlyEven
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem Run.reserve {G : SimpleGraph V} {S labels T final} (run : Run G S labels T final)
    {B : Finset V} (dis : Disjoint S B) : Run G (S∪B) labels (T∪B) final := by
  induction run with
  | refl => exact .refl ..
  | @step S labels T final v mem legal rest ih =>
    apply Run.step v (mem_union_left _ mem) legal
    have eq : (S∪B).erase v=S.erase v∪B := by
      ext w
      simp only [mem_erase,mem_union]
      have offB := disjoint_left.mp dis mem
      grind
    rw [eq]
    exact ih (dis.mono_left (erase_subset ..))

end
end NearlyEven
