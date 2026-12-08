import EdgeInducibility.LinkExtremum
import EdgeInducibility.MatchingBounds
import EdgeInducibility.SixPath

namespace EdgeInducibility
open Filter SimpleGraph
open scoped Classical
noncomputable section

theorem LocalGraph.Iso.acyclic {U V : Type*} {G : LocalGraph U} {H : LocalGraph V}
    (e : G.Iso H) (acyc : H.Acyclic) : G.Acyclic := by
  rintro ⟨k,v,o,a,edge,alt⟩
  refine acyc ⟨k,fun j=>e.vertex (v j),fun j=>e.signs (v j) (o j),
    fun j=>e.signs (v (j+1)) (a j),?_,?_⟩
  · intro i
    rw [←e.preserves]
    exact edge i
  · exact fun i=>(e.signs _).injective.ne (alt i)

/-- A nonacyclic pattern has zero acyclic inducibility, as observed after Definition 4.11. -/
theorem LocalGraph.nonacyclic_aind_zero {V : Type*} [Fintype V] (L : LocalGraph V)
    (h : ¬ L.Acyclic) : L.inducibility true=0 := by
  have vanish (n : ℕ) : L.extremum n true=0 := by
    obtain ⟨H,acyc,eq⟩ := L.extremum_attained n true
    rw [←eq,copies,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S mem
    obtain ⟨e⟩ := mem_copySets.mp mem
    exact h (e.acyclic (acyclic_clone (acyc rfl) _))
  simp [inducibility,vanish]

theorem LocalGraph.cycleThree_not_contracted {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (perf : M.IsPerfectMatching)
    (unique : ∀w,FractionalPerfect G w→w=MatchingCoordinates.matchingWeight M) :
    ¬Nonempty (cycleThree.Iso (MatchingCoordinates.localGraph perf)) := by
  rintro ⟨e⟩
  exact cycleThree_not_acyclic (e.acyclic ((MatchingCoordinates.proposition4_9 perf).mp unique))

/-- The equality asked about in Question 6.2, for the indicated matching. -/
def question6_2 {V : Type*} [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (perf : M.IsPerfectMatching) : Prop :=
  (2:ℝ)^Fintype.card M.edgeSet*(Fintype.card M.edgeSet).factorial/(aut G:ℝ)*edgeInducibility G =
    (MatchingCoordinates.localGraph perf).inducibility true

theorem tight_of_equal_inducibilities {V : Type*} [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (perf : M.IsPerfectMatching) (unique : ∀w,FractionalPerfect G w→w=MatchingCoordinates.matchingWeight M)
    (eq : (MatchingCoordinates.localGraph perf).inducibility true=(MatchingCoordinates.localGraph perf).inducibility false) :
    question6_2 perf := by
  have h := theorem4_12 perf unique
  exact le_antisymm (h.2.trans_eq eq.symm) h.1

/-- Conjecture 6.3 as a proposition. Theorem 4.13 proves its lower bound. -/
def conjecture6_3 : Prop := edgeInducibility (pathGraph 6)=5/372

end
end EdgeInducibility
