import KKEntropy.Forbidding
import Mathlib.Data.List.OfFn

namespace KKEntropy
open Finset
open scoped Classical

variable {V : Type*} {d k m : ℕ}

def initial (h : k ≤ d) (w : Fin d → V) : Fin k → V := w ∘ Fin.castLE h

theorem bag_append (u : Fin k → V) (v : Fin m → V) :
    bag (Fin.append u v) = bag u + bag v := by
  simp [bag, List.ofFn_fin_append]

theorem bag_snoc (u : Fin k → V) (x : V) : bag (Fin.snoc u x) = x ::ₘ bag u := by
  rw [Fin.snoc_eq_append,bag_append]
  rw [←Multiset.singleton_add, Multiset.add_comm {x}]; simp [bag,List.ofFn_succ]

namespace Forbidding
variable [DecidableEq V] {c : ℕ → ℕ} (F : Forbidding V d c)

theorem prefix_mem {S : Finset V} {w : Fin d → V} (h : k≤d)
    (hw : w∈F.tuples S d) : initial h w ∈ F.tuples S k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨hin,hg⟩ := F.mem_tuples.mp hw
  let v := fun i : Fin l => w (Fin.natAdd k i)
  have ew : Fin.append (initial h w) v = w := Fin.append_castAdd_natAdd
  refine F.mem_tuples.mpr ⟨fun i => hin _, F.good_of_add (B := bag v) (by simp) ?_⟩
  rwa [←bag_append,ew]

/-- A fiber over a fixed prefix has the size of its set of ordered suffixes. -/
theorem card_prefix {S : Finset V} (hS : F.Compatible S) (h : k≤d) (u : Fin k → V) :
    ((F.tuples S d).filter fun w => initial h w=u).card =
      if u∈F.tuples S k then ∏ i∈range (d-k), (S.card-c (k+i)) else 0 := by
  classical
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  by_cases hu : u∈F.tuples S k
  · rw [if_pos hu]
    obtain ⟨hin,hg⟩ := F.mem_tuples.mp hu
    have card := F.card_completions (A := bag u) (k := l) hS hg
      (fun x hx => by obtain ⟨i,rfl⟩ := mem_bag.mp hx; exact hin i) (by simp)
    rw [card_bag] at card
    rw [Nat.add_sub_cancel_left, ←card]
    apply card_bij' (fun w _ (i : Fin l) => w (Fin.natAdd k i)) (fun v _ => Fin.append u v)
    case left_inv =>
      intro w hw
      have eq := (mem_filter.mp hw).2
      rw [←eq]
      exact Fin.append_castAdd_natAdd
    case right_inv =>
      intro v _
      funext i
      exact Fin.append_right _ _ _
    case hi =>
      intro w hw
      obtain ⟨hw,eu⟩ := mem_filter.mp hw
      obtain ⟨hwS,hwgood⟩ := F.mem_tuples.mp hw
      refine F.mem_completions.mpr ⟨fun i => hwS _,?_⟩
      rw [←bag_append,←eu]
      exact (show Fin.append (initial h w) (fun i => w (Fin.natAdd k i)) = w from
        Fin.append_castAdd_natAdd).symm ▸ hwgood
    case hj =>
      intro v hv
      obtain ⟨hvS,hvG⟩ := F.mem_completions.mp hv
      refine mem_filter.mpr ⟨F.mem_tuples.mpr ⟨?_,bag_append u v ▸ hvG⟩,?_⟩
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using hin j
        · simpa using hvS j
      · funext i
        exact Fin.append_left' u v i
  · rw [if_neg hu, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwm,eq⟩ := mem_filter.mp hw
    exact hu (eq ▸ F.prefix_mem h hwm)

noncomputable def family (blocks : Finset (Finset V)) : Finset (Fin d → V) :=
  blocks.biUnion (fun S => F.tuples S d)

theorem card_family_prefix (blocks : Finset (Finset V))
    (comp : ∀ S∈blocks, F.Compatible S)
    (disj : (blocks : Set (Finset V)).PairwiseDisjoint (fun S => F.tuples S d))
    (h : k≤d) (u : Fin k → V) :
    ((F.family blocks).filter fun w => initial h w=u).card =
      ∑ S∈blocks, if u∈F.tuples S k then ∏ i∈range (d-k), (S.card-c (k+i)) else 0 := by
  classical
  unfold family
  rw [filter_biUnion, card_biUnion]
  · exact sum_congr rfl (fun S hS => F.card_prefix (comp S hS) h u)
  · intro S hS T hT ne
    exact (disj hS hT ne).mono (filter_subset ..) (filter_subset ..)

/-- Bad neighbors exclude the bad extensions of the existing prefix. -/
noncomputable def neighbors (A : Multiset V) (x : V) : Finset V :=
  if F.good (x ::ₘ A) then F.bad (x ::ₘ A) \ F.bad A else ∅

theorem neighbor_iff {A : Multiset V} {x y : V} (h : A.card+1 < d) :
    y∈F.neighbors A x ↔ F.good (x ::ₘ A) ∧ F.good (y ::ₘ A) ∧ ¬ F.good (y ::ₘ x ::ₘ A) := by
  classical
  by_cases hx : F.good (x ::ₘ A)
  · have ha := F.hereditary (by omega) hx
    simp [neighbors,hx,F.mem_bad (A := x ::ₘ A) (by simpa) hx,F.mem_bad (by omega : A.card < d) ha,and_comm]
  · simp [neighbors,hx]

theorem neighbors_symm {A : Multiset V} {x y : V} (h : A.card+1<d) :
    y∈F.neighbors A x ↔ x∈F.neighbors A y := by
  rw [F.neighbor_iff h,F.neighbor_iff h,Multiset.cons_swap x y]
  tauto

theorem neighbors_card {A : Multiset V} {x : V} (h : A.card+1<d) (hx : F.good (x ::ₘ A)) :
    (F.neighbors A x).card=c (A.card+1)-c A.card := by
  classical
  have ha := F.hereditary (by omega) hx
  have hin : F.bad A ⊆ F.bad (x ::ₘ A) := by
    intro y hy
    apply (F.mem_bad (by simpa) hx).mpr
    rw [Multiset.cons_swap y x]
    exact fun hxy => (F.mem_bad (by omega : A.card < d) ha).mp hy
      (F.hereditary (by simpa) hxy)
  simp [neighbors,hx,card_sdiff_of_subset hin, F.card_bad (by simpa) hx,
    F.card_bad (by omega : A.card < d) ha]

theorem neighbor_closed {S : Finset V} (hs : F.Compatible S) {A : Multiset V} {x y : V}
    (h : A.card+1<d) (ha : ∀ a∈A, a∈S) (hxy : y∈F.neighbors A x) (hx : x∈S) : y∈S := by
  obtain ⟨hg,_,hbad⟩ := (F.neighbor_iff h).mp hxy
  apply hs (x ::ₘ A) (by simpa) hg _ ((F.mem_bad (by simpa) hg).mpr hbad)
  intro a hmem
  rcases Multiset.mem_cons.mp hmem with rfl|ham
  · exact hx
  · exact ha _ ham

theorem snoc_neighbor_mem {S : Finset V} (hs : F.Compatible S) {u : Fin k → V} {x y : V}
    (h : k+1<d) (hxy : y∈F.neighbors (bag u) x) :
    Fin.snoc u x ∈ F.tuples S (k+1) ↔ Fin.snoc u y ∈ F.tuples S (k+1) := by
  have one {a b : V} (hab : b∈F.neighbors (bag u) a) (hu : Fin.snoc u a∈F.tuples S (k+1)) :
      Fin.snoc u b∈F.tuples S (k+1) := by
    obtain ⟨hvals,_⟩ := F.mem_tuples.mp hu
    have huv (i : Fin k) : u i∈S := by simpa using hvals i.castSucc
    refine F.mem_tuples.mpr ⟨Fin.forall_fin_succ'.mpr ⟨?_,?_⟩,?_⟩
    · exact fun i => by simpa using huv i
    · simpa using F.neighbor_closed hs (by simpa) (fun a ha => by
        obtain ⟨i,rfl⟩ := mem_bag.mp ha; exact huv i) hab (by simpa using hvals (Fin.last k))
    · rw [bag_snoc]
      exact ((F.neighbor_iff (by simpa)).mp hab).2.1
  exact ⟨one hxy,one ((F.neighbors_symm (by simpa)).mp hxy)⟩

end Forbidding
end KKEntropy
