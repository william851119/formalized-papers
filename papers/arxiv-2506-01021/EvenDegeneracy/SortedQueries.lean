import EvenDegeneracy.AmbientStars
import EvenDegeneracy.RemovalInputs

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Random UW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ}

def fullPrefix (D : Plan V) (hs : 0<s) (G : SimpleGraph V)
    (ok : Succeeds (trace G (D.blocks s) hs univ 0 D.targets)) : Prefix V s :=
  {D.makePrefix s hs G D.targets.length (by simpa using ok) with
    targets := D.targets
    nd := D.target_nd
    outside := fun _ hx=>D.target_out hx
    success := ok}

omit [Fintype V] in
theorem later_iff (D : Plan V) (pre post : List V) (u : V) (hu : u∈D.U)
    (split : D.targets=pre++u::post) {v : V} (hv : v∈D.U) : v∈post ↔ u<v := by
  let f : V→Bool := fun z=>decide (z∈D.U)
  have ae : (D.A.sort (·≤·)).filter f=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simpa [f] using disjoint_left.mp D.au (show a∈D.A by simpa using ha)
  have ue : (D.U.sort (·≤·)).filter f=D.U.sort (·≤·) := by
    apply List.filter_eq_self.mpr
    intro a ha; simpa [f] using ha
  have order : D.U.sort (·≤·)=pre.filter f ++ u::post.filter f := by
    have h := congrArg (List.filter f) split
    simpa only [targets,List.filter_append,ae,ue,List.nil_append,List.filter_cons,
      show f u=true by simpa [f] using hu,if_true] using h
  have sorted : (D.U.sort (·≤·)).Pairwise (·<·) := D.U.sortedLT_sort.pairwise
  rw [order,List.pairwise_append] at sorted
  have mem : v∈D.U.sort (·≤·) := by simpa using hv
  rw [order,List.mem_append,List.mem_cons] at mem
  constructor
  · intro vp
    exact (List.pairwise_cons.mp sorted.2.1).1 v (List.mem_filter.mpr ⟨vp,by simpa [f] using hv⟩)
  · intro lt
    rcases mem with before|eq|after
    · exact (lt_asymm lt (sorted.2.2 v before u List.mem_cons_self)).elim
    · exact (lt.ne eq.symm).elim
    · exact (List.mem_filter.mp after).1

theorem principal_parity (D : Plan V) (hs : 0<s) (G : SimpleGraph V)
    (ok : Succeeds (trace G (D.blocks s) hs univ 0 D.targets)) (pre : List (Round V))
    (r : Round V) (post : List (Round V)) (split : trace G (D.blocks s) hs univ 0 D.targets=pre++r::post)
    (hu : r.pivot∈D.U) (x : Pair V→Bit) :
    Stars.parity x (Random.star r.pivot r.remaining ∩ Stars.internal D.U)=
      Stars.Side.principalQueries (Stars.sideBits D.U x) ⟨r.pivot,hu⟩ := by
  let F := D.fullPrefix hs G ok
  have inc : D.U⊆F.targets.toFinset := by
    intro u h
    apply List.mem_toFinset.mpr
    exact List.mem_append_right _ (by simpa using h : u∈D.U.sort (·≤·))
  rw [UW.internal_eq_within,F.observation5_8 D.U inc _ _ _ split hu]
  have eq : F.targets=pre.map Round.pivot ++ r.pivot::post.map Round.pivot := by
    rw [←F.all_pivots,show F.tr=pre++r::post from split,List.map_append,List.map_cons]
  rw [←UW.parity_local D.U (post.map Round.pivot).toFinset ⟨r.pivot,hu⟩]
  apply congrArg (Stars.parity (Stars.sideBits D.U x))
  change Stars.row (⟨r.pivot,hu⟩ : D.U) _=Stars.row (⟨r.pivot,hu⟩ : D.U) _
  apply Stars.row_congr
  intro v
  simp only [UW.sideVertices,mem_filter,mem_univ,true_and,List.mem_toFinset]
  exact D.later_iff _ _ _ hu eq v.property

theorem auxiliary_parity (D : Plan V) (hs : 0<s) (G : SimpleGraph V)
    (ok : Succeeds (trace G (D.blocks s) hs univ 0 D.targets)) :
    let run := D.sideRun s hs G ok
    ∀j : Fin run.order.length,∃r∈run.transcript,r.move=.pair (run.order.get j) ∧
      ∀v:D.W,v.val∈r.tested ↔ run.side.queried j v := by
  let run := D.sideRun s hs G ok
  dsimp only
  intro j
  obtain ⟨pre,r,post,split,mv,_,tested⟩ := run.queries_at j
  exact ⟨r,by rw [split]; simp,mv,tested⟩

theorem auxiliary_row (D : SideRun V s) (x : Pair V→Bit) (pre : List (Round V)) (r : Round V)
    (post : List (Round V)) (split : D.transcript=pre++r::post) (v : D.W) (j : Fin D.order.length)
    (used : r.used=j.val) :
    Stars.parity x (Random.star v.val r.remaining∩Stars.internal D.W)=
      Stars.parity (Stars.sideBits D.W x) (D.side.qRow j v) := by
  rw [UW.star_inside v.val v.property,←UW.parity_local D.W r.remaining v]
  have live : UW.sideVertices D.W r.remaining=D.side.remaining j.val := by
    ext w
    simp only [UW.sideVertices,mem_filter,mem_univ,true_and]
    exact (D.remaining_iff pre r post split w).trans (by rw [used])
  rw [live,Stars.Side.qRow]

end
end EvenDegeneracy.OrderedBlocks.Plan
