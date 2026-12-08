import EvenDegeneracy.RemovalTailWords
import EvenDegeneracy.RoundSizes

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Random Real UW CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (D : OrderedBlocks.Plan V)

def schedule (s : ℕ) (hs : 0<s) : Schedule V s := ⟨D.blocks s,hs,D.targets⟩
def principals (t : ℕ) := D.A∪(D.targets.take t).toFinset

def snapshot (s : ℕ) (hs : 0<s) (t : ℕ) (G : SimpleGraph V) :=
  observation G (D.blocks s) hs (D.targets.take t) false D.A (D.principals t)
    (potentialWithin D.W ∪ between (univ\D.W) (D.reserve s))

theorem snapshot_history (hs : 0<s) (t : ℕ) (G H : SimpleGraph V)
    (eq : D.snapshot s hs t G=D.snapshot s hs t H) :
    (D.schedule s hs).history t G=(D.schedule s hs).history t H := congrArg Prod.fst eq

omit [Fintype V] in
theorem principals_spec (t : ℕ) : (∀v∈D.targets.take t,v∈D.principals t) ∧
    D.A⊆D.principals t ∧ Disjoint (D.principals t) D.W := by
  refine ⟨fun v hv=>mem_union_right _ (List.mem_toFinset.mpr hv),subset_union_left,?_⟩
  apply disjoint_left.mpr
  intro v p w
  rcases mem_union.mp p with ha|ht
  · exact disjoint_left.mp D.aw ha w
  · exact D.target_out (List.mem_of_mem_take (List.mem_toFinset.mp ht)) w

omit [Fintype V] in
theorem new_target {t : ℕ} (lt : t<D.targets.length) : D.targets[t]∉D.targets.take t := by
  have sn := D.target_nd.take (i:=t+1)
  rw [List.take_succ_eq_append_getElem lt] at sn
  exact fun mem=>(List.nodup_append.mp sn).2.2 _ mem _ (List.mem_singleton_self _) rfl

omit [Fintype V] in
theorem new_principal {t : ℕ} (lt : t<D.targets.length) (ua : D.A.card≤t) :
    D.targets[t]∉D.principals t := by
  intro p
  obtain ht|ht := mem_union.mp p
  · have aa : D.A.sort (·≤·)=D.targets.take D.A.card := by
      change _=((D.A.sort (·≤·))++D.U.sort (·≤·)).take D.A.card
      simp
    have mem : D.targets[t]∈D.targets.take D.A.card := by rw [←aa]; simp [ht]
    exact D.new_target lt (List.take_subset_take_left D.targets ua mem)
  · exact D.new_target lt (List.mem_toFinset.mp ht)

theorem upcoming_live {t : ℕ} (lt : t<D.targets.length) (hs : 0<s) (G : SimpleGraph V)
    (ok : Succeeds ((D.schedule s hs).history t G)) :
    D.targets[t]∈(D.makePrefix s hs G t ok).left := by
  let F := D.makePrefix s hs G t ok
  change _∈univ\(removed F.tr).toFinset
  rw [removed_eq F.tr F.success,F.all_pivots]
  refine mem_sdiff.mpr ⟨mem_univ _,fun mem=>?_⟩
  rcases mem_union.mp mem with old|aux
  · exact D.new_target lt (List.mem_toFinset.mp old)
  · obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp aux)
    exact D.target_out (List.getElem_mem lt) (hi ▸ (F.cyclic i).1)

omit [Fintype V] in
theorem reserve_lower (s : ℕ) : D.W.card/(s+1)≤(D.reserve s).card := by
  have c := OrderedBlocks.vertex_card D.W s (0 : Fin (s+1))
  exact (Nat.le_add_right ..).trans_eq c.symm

omit [Fintype V] in
theorem block_lower (s : ℕ) (hs : 0<s) (N : ℕ) : D.W.card/(s+1)≤(blockAt (D.blocks s) hs N).card := by
  have c := OrderedBlocks.vertex_card D.W s ⟨N%s+1,by have := Nat.mod_lt N hs; omega⟩
  exact (Nat.le_add_right ..).trans_eq c.symm

end
end EvenDegeneracy.OrderedBlocks.Plan
