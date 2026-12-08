import EvenDegeneracy.Stars.Regions

namespace EvenDegeneracy.Stars.Side
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ} (D : Side V s N) (η : ℕ)

def qRow (j : Fin N) (v : V) := star v (D.remaining j.val)
def pRow (v : V) := forward v ∩ D.unobserved η
def q₀ (v : V) := star v (D.kept ∪ D.late η)
def q₁ (v : V) := star v (D.leftOutside η)
def q₂ (v : V) := star v (D.rightOutside η)

def leaf (v u : V) : Prop :=
  (v∈D.kept ∧ u∈D.kept ∧ ¬(v∈D.exposed η ∧ u∈D.exposed η)) ∨
  (v∈D.early η ∧ u∈D.leftOutside η) ∨
  (v∈D.late η ∧ u∈D.rightOutside η) ∨ (u∈D.late η ∧ v∈D.rightOutside η)

private theorem q_inter {j : Fin N} {v : V} (q : D.queried j v) (sep : 2*η≤N) :
    D.qRow j v ∩ D.unobserved η = row v (D.leaf η v) := by
  rw [qRow,star,D.unobserved_eq,restrict_row (D.unknown_symm η)]
  exact row_congr (D.query_unknown η q sep)

/-- Differences of two query rows at the same center contain only exposed edges. -/
theorem differences_exposed {j l : Fin N} {v : V} (q : D.queried j v) (q' : D.queried l v)
    (sep : 2*η≤N) : Disjoint (D.qRow j v \ D.qRow l v) (D.unobserved η) := by
  have eq := (D.q_inter η q sep).trans (D.q_inter η q' sep).symm
  apply disjoint_left.mpr
  intro e h u
  exact (mem_sdiff.mp h).2 (mem_inter.mp (eq ▸ mem_inter.mpr ⟨(mem_sdiff.mp h).1,u⟩)).1

/-- Equation (5.7). -/
theorem eq5_7 {v : V} {j : Fin N} (vQ : v∈D.rightOutside η) (q : D.queried j v)
    (sep : 2*η≤N) : D.qRow j v ∩ D.unobserved η = D.q₀ η v := by
  rw [D.q_inter η q sep]
  apply row_congr
  intro u
  have hv := (mem_sdiff.mp vQ).1
  have abs := (mem_sdiff.mp vQ).2
  have hp : v∉D.early η := fun h => D.early_not_kept h hv
  have hl : v∉D.late η := fun h => D.late_not_kept h hv
  simp [leaf,vQ,hv,abs,hp,hl]

/-- Equation (5.8). -/
theorem eq5_8 {v : V} {j : Fin N} (vP : v∈D.early η) (q : D.queried j v)
    (sep : 2*η≤N) : D.qRow j v ∩ D.unobserved η = D.q₁ η v := by
  rw [D.q_inter η q sep]
  apply row_congr
  intro u
  have nk := D.early_not_kept vP
  have nl := D.early_not_late sep vP
  have nt : v∉D.rightOutside η := fun h => nk (mem_sdiff.mp h).1
  simp [leaf,vP,nk,nl,nt]

/-- Equation (5.9). A late center can be in Tᴾ. Its query then comes after
all early vertices have been deleted, which removes its potential Σ₁ edges. -/
theorem eq5_9 {v : V} {j : Fin N} (vL : v∈D.late η) (q : D.queried j v)
    (sep : 2*η≤N) : D.qRow j v ∩ D.unobserved η = D.q₂ η v := by
  rw [D.q_inter η q sep]
  apply row_congr
  intro u
  have nk := D.late_not_kept vL
  have np : v∉D.early η := fun h => D.early_not_late sep h vL
  have nt : v∉D.rightOutside η := fun h => nk (mem_sdiff.mp h).1
  simp [leaf,vL,nk,np,nt]

theorem q_exposed_center {v : V} {j : Fin N} (va : v∈D.exposed η) (q : D.queried j v)
    (sep : 2*η≤N) : D.qRow j v ∩ D.unobserved η = star v D.kept ∩ D.unobserved η := by
  rw [D.q_inter η q sep,D.unobserved_eq,star,restrict_row (D.unknown_symm η)]
  apply row_congr
  intro u
  have k := (mem_inter.mp va).1
  have np : v∉D.early η := fun h => D.early_not_kept h k
  have nl : v∉D.late η := fun h => D.late_not_kept h k
  have nt : v∉D.rightOutside η := fun h => (mem_sdiff.mp h).2 va
  have up := D.early_not_kept (η:=η) (v:=u)
  simp only [leaf,unknown,va,k,np,nl,nt,true_and,false_and,and_false,or_false,false_or]
  tauto

theorem q_unlisted {v : V} {j : Fin N} (k : v∉D.kept) (p : v∉D.early η)
    (l : v∉D.late η) (q : D.queried j v) (sep : 2*η≤N) :
    D.qRow j v ∩ D.unobserved η = ∅ := by
  rw [D.q_inter η q sep]
  have nt : v∉D.rightOutside η := fun h => k (mem_sdiff.mp h).1
  simp [row,leaf,k,p,l,nt]

omit [Fintype V] in
theorem early_active {v : V} (h : v∈D.early η) : 0<D.block v := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  rw [D.cyclic]
  omega

omit [Fintype V] in
theorem late_active {v : V} (h : v∈D.late η) : 0<D.block v := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  rw [D.cyclic]
  omega

theorem right_active {v : V} (h : v∈D.rightOutside η) : 0<D.block v := by
  have non := D.right_not_front h
  by_contra! bad
  exact non (mem_filter.mpr ⟨mem_univ _,bad.trans (Nat.zero_le η)⟩)

end
end EvenDegeneracy.Stars.Side
