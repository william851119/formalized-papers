import BrownErdosSos.Conflicts

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {N q : ℕ} {B : Graph V} {F : Fin q→Transversal V N}

/-- Each recorded cycle is a Berge cycle on the actual labelled junctions.
The cyclic order can start at any incident copy and includes cycles of length two. -/
theorem CycleFits.to_cycle [NeZero q] {c : CycleCode B q} (fit : CycleFits F c) (two : 2≤q) :
    Nonempty (IncidenceCycle (fun (z : junctions B F) i=>i∈junctionScope F z.val) q) := by
  have full (i : Fin q) : cycleMark F c i∈junctions B F := by
    apply mem_filter.mpr
    refine ⟨mem_sigma.mpr ⟨mem_univ _,mem_image.mpr ⟨c.1 i,mem_univ _,rfl⟩⟩,?_⟩
    apply one_lt_card.mpr
    refine ⟨c.1 i,mem_filter.mpr ⟨mem_univ _,rfl⟩,c.1 (nextIndex i),fit.2.2 i,?_⟩
    intro eq
    have same := fit.1 eq
    rw [nextIndex_eq] at same
    have zero := add_right_inj (a:=i) |>.mp (show i+0=i+1 by simpa using same)
    have vals := congrArg Fin.val zero
    simp [Nat.mod_eq_of_lt (show 1<q by omega)] at vals
  refine ⟨⟨⟨fun i=>⟨cycleMark F c i, full i⟩,fun _ _ e=>fit.2.1 (congrArg Subtype.val e)⟩,
    ⟨c.1,fit.1⟩,fun i=>mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩⟩
  intro i
  change c.1 (i+1)∈junctionScope F (cycleMark F c i)
  simpa only [nextIndex_eq] using fit.2.2 i

end
end BrownErdosSos.Alteration
