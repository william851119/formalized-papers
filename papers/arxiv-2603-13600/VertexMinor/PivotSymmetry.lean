import VertexMinor.BipartitePivot

namespace VertexMinor.Bipartite
open EvenDegeneracy.Random Kernel SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {u v x y : V}

/-- The two three-complement descriptions of an edge pivot coincide. -/
theorem pivot_comm (e : G.Adj u v) : pivot G u v=pivot G v u := by
  ext x y
  by_cases same : x=y
  · subst y; simp
  have first (z : V) (zu : z≠u) (zv : z≠v) :
      (pivot G u v).Adj u z ↔ (pivot G v u).Adj u z :=
    (pivot_left e zu zv).trans (pivot_right e.symm zv zu).symm
  have second (z : V) (zu : z≠u) (zv : z≠v) :
      (pivot G u v).Adj v z ↔ (pivot G v u).Adj v z :=
    (pivot_right e zu zv).trans (pivot_left e.symm zv zu).symm
  by_cases xu : x=u <;> by_cases xv : x=v <;> by_cases yu : y=u <;> by_cases yv : y=v
  all_goals try subst x
  all_goals try subst y
  all_goals first
    | contradiction
    | exact iff_of_true (pivot_on e) (pivot_on e.symm).symm
    | exact iff_of_true (pivot_on e).symm (pivot_on e.symm)
    | exact first _ (by assumption) (by assumption)
    | exact second _ (by assumption) (by assumption)
    | rw [(pivot G u v).adj_comm,(pivot G v u).adj_comm]; exact first _ (by assumption) (by assumption)
    | rw [(pivot G u v).adj_comm,(pivot G v u).adj_comm]; exact second _ (by assumption) (by assumption)
    | have bits : of_adj (pivot G u v) x y=of_adj (pivot G v u) x y := by
        rw [pivot_outside e xu xv yu yv same,pivot_outside e.symm xv xu yv yu same]; ring
      simpa [of_adj] using (congrArg (·=(1:Bit)) bits).to_iff

/-- On the remaining vertices the three nonzero neighborhood types form
exactly the parts of the complete tripartite graph to toggle. -/
theorem pivot_tripartite (e : G.Adj u v) (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) (xy : x≠y) :
    let a := (of_adj G x u,of_adj G x v)
    let b := (of_adj G y u,of_adj G y v)
    of_adj (pivot G u v) x y=of_adj G x y + if a≠(0,0) ∧ b≠(0,0) ∧ a≠b then 1 else 0 := by
  intro a b
  rw [pivot_outside e xu xv yu yv xy]
  rcases bit_cases (of_adj G x u) with h|h <;> rcases bit_cases (of_adj G x v) with k|k <;>
    rcases bit_cases (of_adj G y u) with l|l <;> rcases bit_cases (of_adj G y v) with m|m <;>
    simp [a,b,h,k,l,m,CharTwo.add_cancel_right]

end
end VertexMinor.Bipartite
