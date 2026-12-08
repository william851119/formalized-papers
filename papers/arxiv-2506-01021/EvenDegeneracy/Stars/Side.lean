import EvenDegeneracy.Random.GraphLaw

namespace EvenDegeneracy.Stars
open Finset Random
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {s N : ℕ}

/-- A successful transcript restricted to one side. Block zero is the reserved
block, and the deleted vertices visit blocks 1,…,s cyclically. -/
structure Side (V : Type*) [LinearOrder V] (s N : ℕ) where
  block : V → ℕ
  bound : ∀ v, block v ≤ s
  reverse : Antitone block
  removed : Fin N ↪ V
  cyclic : ∀ i, block (removed i) = i.val % s + 1

namespace Side
variable (D : Side V s N)

def remaining (j : ℕ) := univ.filter fun v => ∀ i : Fin N, i.val<j → D.removed i≠v
def kept := D.remaining N
def early (η : ℕ) := (univ.filter (fun i : Fin N => i.val<η)).map D.removed
def late (η : ℕ) := (univ.filter (fun i : Fin N => N-η ≤ i.val)).map D.removed
def front (η : ℕ) := univ.filter fun v => D.block v≤η
def lastBlocks (η : ℕ) := univ.filter fun v => ∃ i∈D.late η, D.block i=D.block v
def exposed (η : ℕ) := D.kept ∩ (D.front η ∪ D.lastBlocks η)
def leftOutside (η : ℕ) := (D.kept ∪ D.late η) \ D.front η
def rightOutside (η : ℕ) := D.kept \ D.exposed η

def queried (i : Fin N) (v : V) := D.block v = i.val%s+1 ∧ v∈D.remaining i.val
def visits (v : V) := univ.filter fun i : Fin N => D.queried i v

@[simp] theorem mem_remaining {j : ℕ} {v : V} :
    v∈D.remaining j ↔ ∀ i : Fin N, i.val<j → D.removed i≠v := by simp [remaining]

@[simp] theorem removed_remaining (i : Fin N) (j : ℕ) :
    D.removed i ∈ D.remaining j ↔ j ≤ i.val := by
  simp only [mem_remaining,D.removed.injective.ne_iff]
  exact ⟨fun h => by by_contra! lt; exact h i lt rfl, fun le t lt eq => by subst t; omega⟩

@[simp] theorem removed_not_kept (i : Fin N) : D.removed i ∉ D.kept := by simp [kept]

theorem kept_remaining {v : V} (h : v∈D.kept) (i : Fin N) : v∈D.remaining i.val := by
  rw [kept,mem_remaining] at h
  exact (D.mem_remaining).mpr fun t _ => h t t.isLt

omit [Fintype V] in
@[simp] theorem removed_early (i : Fin N) (η : ℕ) : D.removed i∈D.early η ↔ i.val<η := by
  simp [early]

omit [Fintype V] in
@[simp] theorem removed_late (i : Fin N) (η : ℕ) : D.removed i∈D.late η ↔ N-η ≤ i.val := by
  simp [late]

theorem early_front (η : ℕ) : D.early η ⊆ D.front η := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  have lt := (D.removed_early i η).mp (mem_map.mpr ⟨i,hi,rfl⟩)
  simp only [front,mem_filter,mem_univ,true_and,D.cyclic]
  have := Nat.mod_le i.val s
  omega

theorem early_not_kept {η : ℕ} {v : V} (hv : v∈D.early η) : v∉D.kept := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv
  exact D.removed_not_kept i

theorem late_not_kept {η : ℕ} {v : V} (hv : v∈D.late η) : v∉D.kept := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv
  exact D.removed_not_kept i

omit [Fintype V] in
theorem early_not_late {η : ℕ} (sep : 2*η≤N) {v : V} (hv : v∈D.early η) : v∉D.late η := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  have lt := (mem_filter.mp hi).2
  rw [removed_late]
  omega

theorem outside_later {η : ℕ} {v u : V} (hv : v∈D.leftOutside η) (hu : u∈D.front η) : v<u := by
  apply lt_of_not_ge
  intro le
  exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,(D.reverse le).trans (mem_filter.mp hu).2⟩)

theorem right_not_front {v : V} {η : ℕ} (hv : v∈D.rightOutside η) : v∉D.front η := by
  intro h
  exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨(mem_sdiff.mp hv).1,mem_union_left _ h⟩)

theorem right_left {η : ℕ} : D.rightOutside η ⊆ D.leftOutside η := by
  intro v hv
  exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hv).1,D.right_not_front hv⟩

theorem late_in_lastBlocks {η : ℕ} {v : V} (h : v∈D.late η) : v∈D.lastBlocks η :=
  mem_filter.mpr ⟨mem_univ _,v,h,rfl⟩

theorem query_before_late {v : V} {η : ℕ} (hv : v∈D.rightOutside η) {j : Fin N}
    (query : D.queried j v) : j.val < N-η := by
  by_contra! le
  have inLate := (D.removed_late j η).mpr le
  have cls := (D.cyclic j).trans query.1.symm
  exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨(mem_sdiff.mp hv).1,mem_union_right _
    (mem_filter.mpr ⟨mem_univ _,D.removed j,inLate,cls⟩)⟩)

theorem late_remaining {η : ℕ} {j : Fin N} (le : j.val≤N-η) {v : V} (hv : v∈D.late η) :
    v∈D.remaining j.val := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  exact (D.removed_remaining i _).mpr (le.trans (mem_filter.mp hi).2)

theorem early_absent {η : ℕ} {j : Fin N} (le : η≤j.val) {v : V} (hv : v∈D.early η) :
    v∉D.remaining j.val := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  rw [removed_remaining]
  have := (mem_filter.mp hi).2
  omega

theorem query_after_early {η : ℕ} {v : V} (hv : v∉D.front η) {j : Fin N}
    (query : D.queried j v) : η≤j.val := by
  have notle : ¬ D.block v≤η := fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [query.1] at notle
  have := Nat.mod_le j.val s
  omega

theorem visit_removed (i j : Fin N) :
    j∈D.visits (D.removed i) ↔ j.val%s=i.val%s ∧ j.val ≤ i.val := by
  simp only [visits,mem_filter,mem_univ,true_and,queried,D.cyclic,Nat.add_right_cancel_iff,removed_remaining]
  rw [eq_comm]

theorem visit_kept {v : V} (keep : v∈D.kept) (j : Fin N) :
    j∈D.visits v ↔ D.block v=j.val%s+1 := by
  simp only [visits,mem_filter,mem_univ,true_and,queried,D.kept_remaining keep j,and_true]

theorem visit_exists {v : V} (active : 0<D.block v) (sn : s≤N) : (D.visits v).Nonempty := by
  by_cases h : v∈D.kept
  · let j : Fin N := ⟨D.block v-1,by have := D.bound v; omega⟩
    refine ⟨j,(D.visit_kept h j).mpr ?_⟩
    have jl : j.val<s := by dsimp [j]; have := D.bound v; omega
    rw [Nat.mod_eq_of_lt jl]
    dsimp [j]; omega
  · simp only [kept,mem_remaining,not_forall,not_not] at h
    obtain ⟨i,_,rfl⟩ := h
    exact ⟨i,(D.visit_removed i i).mpr ⟨rfl,le_rfl⟩⟩

end Side
end
end EvenDegeneracy.Stars
