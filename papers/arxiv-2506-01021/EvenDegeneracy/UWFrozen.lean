import EvenDegeneracy.UWVisitGrid
import EvenDegeneracy.UWObservations

namespace EvenDegeneracy.UW.Prefix
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

theorem reserve_live {r : Round V} (hr : r∈F.tr) : F.reserve⊆r.remaining := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem hr
  have eq := F.live_eq false pre r post split
  intro v hv
  have used := (prefix_state F.G F.B F.hs univ 0 F.targets pre r post split).2.1
  have len : r.used≤F.order.length := by simp [order,used,split,helpers]
  have mem : v∈(F.grid false).alive r.used := mem_filter.mpr
    ⟨F.reserve_sub hv,((F.grid false).time_reserve hv).symm ▸ len⟩
  exact (mem_inter.mp (eq ▸ mem)).1

theorem reserve_left : F.reserve⊆F.left := by
  intro v hv
  have mem : v∈(F.grid false).alive F.order.length :=
    mem_filter.mpr ⟨F.reserve_sub hv,((F.grid false).time_reserve hv).ge⟩
  exact (mem_inter.mp (F.left_eq false ▸ mem)).1

def principalLive (A : Finset V) (u : V) :=
  if u∈A then univ else
    if h : ∃r∈F.tr,r.pivot=u then h.choose.remaining else F.left

theorem principal_reserve (A : Finset V) (u : V) : F.reserve⊆F.principalLive A u := by
  unfold principalLive
  split
  · exact subset_univ _
  · split
    · rename_i h; exact F.reserve_live h.choose_spec.1
    · exact F.reserve_left

theorem queried_principal (A : Finset V) (r : Round V) (hr : r∈F.tr) (off : r.pivot∉A) :
    F.principalLive A r.pivot=r.remaining := by
  have ex : ∃z∈F.tr,z.pivot=r.pivot := ⟨r,hr,rfl⟩
  simp only [principalLive,if_neg off,dif_pos ex]
  have nd : (F.tr.map Round.pivot).Nodup := F.all_pivots ▸ F.nd
  exact congrArg Round.remaining (List.inj_on_of_nodup_map nd ex.choose_spec.1 hr ex.choose_spec.2)

theorem next_principal (A : Finset V) {u : V} (off : u∉A) (fresh : u∉F.targets) :
    F.principalLive A u=F.left := by
  have no : ¬∃r∈F.tr,r.pivot=u := by
    rintro ⟨r,hr,eq⟩; exact fresh (F.all_pivots ▸ List.mem_map.mpr ⟨r,hr,eq⟩)
  simp [principalLive,off,no]

def candidateBlock (j : ℕ) := blockAt F.B F.hs j ∩ F.liveRow j

theorem visited_candidates (i : Fin F.order.length) :
    (F.visitedRound i).tested=F.candidateBlock i.val := by
  obtain ⟨pre,post,split,mv,used⟩ := F.visited_spec i
  have tested := (prefix_state F.G F.B F.hs univ 0 F.targets pre _ post split).2.2.1
  simp [tested (by simp [mv]),used,candidateBlock,liveRow,i.isLt]

theorem current_candidates : F.candidateBlock F.order.length=blockAt F.B F.hs F.order.length∩F.left := by
  simp [candidateBlock,liveRow]

theorem candidate_index (extra : Bool) (j : Fin (F.order.length+extra.toNat)) (v : V) :
    v∈F.candidateBlock j.val ↔
      v∈F.W ∧ F.label v=j.val%s+1 ∧ j.val≤(F.grid extra).time v := by
  have live : F.liveRow j.val ∩ F.W=(F.grid extra).alive j.val := by
    by_cases h : j.val<F.order.length
    · obtain ⟨pre,post,split,_,used⟩ := F.visited_spec ⟨j.val,h⟩
      rw [liveRow,dif_pos h,F.live_eq extra _ _ _ split,used]
    · have hb : extra.toNat≤1 := by cases extra <;> decide
      have endEq : j.val=F.order.length := by have := j.isLt; omega
      rw [endEq,liveRow,dif_neg (lt_irrefl _),F.left_eq]
  have lever := Finset.ext_iff.mp live v
  simp only [Grid.alive,mem_inter,mem_filter] at lever
  change v∈F.liveRow j.val ∧ v∈F.W ↔ v∈F.W ∧ j.val≤(F.grid extra).time v at lever
  change v∈F.B _ ∩ F.liveRow j.val ↔ _
  rw [mem_inter,F.partition]
  constructor
  · intro h; exact ⟨h.1.1,h.1.2,(lever.mp ⟨h.2,h.1.1⟩).2⟩
  · intro h; exact ⟨⟨h.1,h.2.1⟩,(lever.mpr ⟨h.1,h.2.2⟩).1⟩

/-- The actual rows on all potential edges, with the Bernoulli branch choosing whether
to include the new block's queries. -/
def fullRows (extra : Bool) (A P : Finset V) :=
  (F.grid extra).actualRow P (fun u=>F.principalLive A u.val)
    (fun k=>F.liveRow ((F.grid extra).start k))

theorem transformed_rows (extra : Bool) (A P : Finset V) (disj : Disjoint P F.W) :
    ∃ e : Fin (Fintype.card ((F.grid extra).Index P)) ≃ (F.grid extra).Index P,
      Transformed ((F.grid extra).eta:ℝ) (fun i=>F.fullRows extra A P (e i) ∩ (F.grid extra).sigma) := by
  obtain ⟨e,cert⟩ := (F.grid extra).lemma4_4 P disj
  refine ⟨e,?_⟩
  simpa only [fullRows,(F.grid extra).actual_restriction P disj _ _ (fun u=>F.principal_reserve A u.val)
    (F.liveRow_eq extra)] using cert

end
end EvenDegeneracy.UW.Prefix
