import EvenDegeneracy.RemovalTailWords
import EvenDegeneracy.UWAtom
import EvenDegeneracy.RoundSizes

namespace EvenDegeneracy.UW
open Finset Random Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ}

/-- An arbitrary ordered input of Definition 4.1. The complement of the two lists
is W, and the label in Fin (s+1) specifies the reserve or one of the s active blocks. -/
structure Input (V : Type*) (s : ℕ) where
  a : List V
  u : List V
  distinct : (a++u).Nodup
  label : V→Fin (s+1)
  hs : 0<s

namespace Input
variable (I : Input V s)

def targets := I.a++I.u
def A := I.a.toFinset
def W := (univ : Finset V)\I.targets.toFinset
def bin (j : Fin (s+1)) := I.W.filter (fun v=>I.label v=j)
def Balanced := ∀i j,(I.bin i).card≤(I.bin j).card+1
def schedule : Schedule V s := ⟨fun i=>I.bin i.succ,I.hs,I.targets⟩
def principals (t : ℕ) := I.A∪(I.targets.take t).toFinset
def snapshot (t : ℕ) (G : SimpleGraph V) :=
  observation G I.schedule.blocks I.hs (I.targets.take t) false I.A (I.principals t)
    (potentialWithin I.W ∪ between (univ\I.W) (I.bin 0))

theorem total : Fintype.card V=I.a.length+I.u.length+I.W.card := by
  have size : I.targets.toFinset.card=I.a.length+I.u.length := by
    exact (List.toFinset_card_of_nodup I.distinct).trans (List.length_append)
  have le := card_le_univ I.targets.toFinset
  unfold W
  rw [card_sdiff_of_subset (subset_univ _),size,card_univ]
  omega

theorem lower_bin (bal : I.Balanced) (j : Fin (s+1)) : I.W.card/(s+1)≤(I.bin j).card := by
  have total : ∑i : Fin (s+1),(I.bin i).card=I.W.card := by
    simpa [bin] using (sum_card_fiberwise_eq_card_filter (s:=I.W) (t:=(univ : Finset (Fin (s+1)))) (g:=I.label))
  have lt : I.W.card<(s+1)*((I.bin j).card+1) := by
    calc I.W.card = ∑i : Fin (s+1),(I.bin i).card := total.symm
         _ < ∑ _ : Fin (s+1),((I.bin j).card+1) := sum_lt_sum (fun i _=>bal i j) ⟨j,mem_univ _,by omega⟩
         _ = _ := by simp
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using lt))

omit [Fintype V] [LinearOrder V] in
theorem new_target {t : ℕ} (lt : t<I.targets.length) : I.targets[t]∉I.targets.take t := by
  have nd : (I.targets.take (t+1)).Nodup := I.distinct.take
  rw [List.take_succ_eq_append_getElem lt] at nd
  exact fun mem=>(List.nodup_append.mp nd).2.2 _ mem _ (List.mem_singleton_self _) rfl

theorem principal_set (t : ℕ) : (∀v∈I.targets.take t,v∈I.principals t) ∧
    I.A⊆I.principals t ∧ Disjoint (I.principals t) I.W := by
  refine ⟨fun v hv=>mem_union_right _ (List.mem_toFinset.mpr hv),subset_union_left,?_⟩
  apply disjoint_left.mpr
  intro v pv wv
  apply (mem_sdiff.mp wv).2
  apply List.mem_toFinset.mpr
  rcases mem_union.mp pv with ha|ht
  · exact List.mem_append_left _ (List.mem_toFinset.mp ha)
  · exact List.mem_of_mem_take (List.mem_toFinset.mp ht)

omit [Fintype V] in
theorem fresh_U {t : ℕ} (lt : t<I.targets.length) (afterA : I.a.length≤t) :
    I.targets[t]∉I.principals t := by
  have before : I.targets.take I.a.length=I.a := List.take_append_length
  intro h
  apply I.new_target lt
  rcases mem_union.mp h with ha|ht
  · exact List.take_subset_take_left I.targets afterA (before.symm ▸ List.mem_toFinset.mp ha)
  · exact List.mem_toFinset.mp ht

def makePrefix (t : ℕ) (G : SimpleGraph V) (ok : Succeeds (I.schedule.history t G)) : Prefix V s where
  G := G
  W := I.W
  reserve := I.bin 0
  label v := (I.label v).val
  reserve_sub := filter_subset _ _
  label_zero := fun v h=>congrArg Fin.val (mem_filter.mp h).2
  B := I.schedule.blocks
  partition := fun j v=>by
    change v∈I.W.filter _ ↔ _
    rw [mem_filter]
    exact and_congr Iff.rfl Fin.ext_iff
  hs := I.hs
  targets := I.targets.take t
  nd := I.distinct.take
  outside := fun v h wv=>(mem_sdiff.mp wv).2 (List.mem_toFinset.mpr (List.mem_of_mem_take h))
  success := ok

theorem target_off {t : ℕ} (lt : t<I.targets.length) : I.targets[t]∉I.W :=
  fun h=>(mem_sdiff.mp h).2 (List.mem_toFinset.mpr (List.getElem_mem lt))

theorem next_live {t : ℕ} (lt : t<I.targets.length) (G : SimpleGraph V) (ok : Succeeds (I.schedule.history t G)) :
    I.targets[t]∈(I.makePrefix t G ok).left := by
  let F := I.makePrefix t G ok
  change _∈univ\(removed F.tr).toFinset
  rw [removed_eq F.tr F.success,F.all_pivots]
  refine mem_sdiff.mpr ⟨mem_univ _,fun h=>?_⟩
  rcases mem_union.mp h with old|aux
  · exact I.new_target lt (List.mem_toFinset.mp old)
  · obtain ⟨i,eq⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp aux)
    exact I.target_off lt (eq ▸ (F.cyclic i).1)

end Input
end
end EvenDegeneracy.UW
