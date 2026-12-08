import EvenDegeneracy.Stars.Edges

namespace EvenDegeneracy.Stars.Side
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ} (D : Side V s N) (η : ℕ)

def sigma0 := internal D.kept \ internal (D.exposed η)
def sigma1 := cross (D.early η) (D.leftOutside η)
def sigma2 := cross (D.late η) (D.rightOutside η)
def unobserved := D.sigma0 η ∪ D.sigma1 η ∪ D.sigma2 η

def unknown (v u : V) : Prop :=
  (v∈D.kept ∧ u∈D.kept ∧ ¬(v∈D.exposed η ∧ u∈D.exposed η)) ∨
  (v∈D.early η ∧ u∈D.leftOutside η) ∨ (u∈D.early η ∧ v∈D.leftOutside η) ∨
  (v∈D.late η ∧ u∈D.rightOutside η) ∨ (u∈D.late η ∧ v∈D.rightOutside η)

theorem unknown_symm (v u : V) : D.unknown η v u ↔ D.unknown η u v := by unfold unknown; tauto

theorem unobserved_eq : D.unobserved η = edges (D.unknown η) := by
  ext e
  simp only [unobserved,sigma0,sigma1,sigma2,internal,cross,mem_union,mem_sdiff,mem_edges,unknown]
  tauto

theorem observed_front {v u : V} (hv : v∈D.front η) (hu : u∈D.front η) : ¬D.unknown η v u := by
  have frontEx : ∀ z∈D.front η, z∈D.kept → z∈D.exposed η :=
    fun _ h k => mem_inter.mpr ⟨k,mem_union_left _ h⟩
  have nf : ∀z∈D.leftOutside η, z∉D.front η := fun _ h => (mem_sdiff.mp h).2
  unfold unknown
  grind [D.right_not_front]

theorem forward_empty {v : V} (abs : v∉D.leftOutside η) :
    forward v ∩ D.unobserved η = ∅ := by
  rw [eq_empty_iff_forall_notMem,D.unobserved_eq]
  intro e h
  obtain ⟨fwd,unk⟩ := mem_inter.mp h
  rw [mem_forward] at fwd
  rw [mem_edges,fwd] at unk
  have vi : v < hi e := fwd ▸ endpoints_lt e
  by_cases inFront : v∈D.front η
  · have b := (D.reverse vi.le).trans (mem_filter.mp inFront).2
    exact D.observed_front η inFront (mem_filter.mpr ⟨mem_univ _,b⟩) unk
  · have noK : v∉D.kept := fun h => abs (mem_sdiff.mpr ⟨mem_union_left _ h,inFront⟩)
    have noL : v∉D.late η := fun h => abs (mem_sdiff.mpr ⟨mem_union_right _ h,inFront⟩)
    have noP : v∉D.early η := fun h => inFront (D.early_front η h)
    have noT : v∉D.rightOutside η := fun h => abs (D.right_left h)
    unfold unknown at unk
    tauto

/-- What remains of a query at *any* visit. In particular the difference
between two queried stars at one center is completely exposed. -/
theorem query_unknown {j : Fin N} {v : V} (query : D.queried j v) (sep : 2*η≤N) (u : V) :
    (u∈D.remaining j.val ∧ D.unknown η v u) ↔
      (v∈D.kept ∧ u∈D.kept ∧ ¬(v∈D.exposed η ∧ u∈D.exposed η)) ∨
      (v∈D.early η ∧ u∈D.leftOutside η) ∨
      (v∈D.late η ∧ u∈D.rightOutside η) ∨ (u∈D.late η ∧ v∈D.rightOutside η) := by
  unfold unknown
  constructor
  · rintro ⟨mem,h⟩
    have impossible : ¬(u∈D.early η ∧ v∈D.leftOutside η) := fun a =>
      D.early_absent (D.query_after_early (mem_sdiff.mp a.2).2 query) a.1 mem
    tauto
  · intro cases
    refine ⟨?_,by tauto⟩
    rcases cases with a|⟨pv,tu⟩|⟨_,tu⟩|⟨lu,tv⟩
    · exact D.kept_remaining a.2.1 j
    · rcases mem_union.mp (mem_sdiff.mp tu).1 with k|l
      · exact D.kept_remaining k j
      · obtain ⟨i,hi,rfl⟩ := mem_map.mp pv
        have before := (D.removed_remaining i j.val).mp query.2
        have start := (mem_filter.mp hi).2
        exact D.late_remaining (by omega) l
    · exact D.kept_remaining (mem_sdiff.mp tu).1 j
    · exact D.late_remaining (D.query_before_late tv query).le lu

end
end EvenDegeneracy.Stars.Side
