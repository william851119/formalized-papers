import NearlyEven.FamilyScan
import NearlyEven.PrivateBlocks
import NearlyEven.ChildReduction

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random Real
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [d : DecidableEq V] {n : ℕ} {p : ℝ} {J : Instance V p n}
  [ord : LinearOrder V] {A C D : Finset V}
  (w : ChildSpec J A C D (family A ⌈sqrt (A.card:ℝ)⌉₊))

include w in
/-- The missing block is absent from both the scan and its initial parity adjustments. -/
theorem badScan_depends : Depends (univ\privateBlock A C) (badScan J D A) := by
  obtain rfl : d=ord.toDecidableEq := Subsingleton.elim ..
  intro ω η same
  have xc {x : V} (hx : x∈J.X) : x∉C :=
    fun hc=>disjoint_left.mp J.disjoint hx (w.inB (mem_union_right _ hc))
  have edge {x y : V} (hx : x∉C) (hy : y∉C) :
      edgeBit (J.graph ω) x y=edgeBit (J.graph η) x y := by
    by_cases eq : x=y
    · subst y; simp
    let e := pair x y eq
    change encode (J.graph ω) e=encode (J.graph η) e
    rw [encode_graph,encode_graph]
    split
    · rfl
    · apply same
      apply mem_sdiff.mpr ⟨mem_univ _,?_⟩
      rw [private_edge e (rfl : e.val=s(x,y))]
      exact fun h=>h.elim (fun z=>hx z.1) (fun z=>hy z.1)
  have initial (U : Finset V) (x : V) (hx : x∉C) : J.labels ω U x=J.labels η U x := by
    unfold Instance.labels
    split
    · rfl
    · simp only [labelAfter]
      rw [same (.inr x) (mem_sdiff.mpr ⟨mem_univ _,fun m=>hx (private_bit.mp m)⟩)]
      congr 1
      exact sum_congr rfl (fun y hy=>edge hx (xc (mem_sdiff.mp hy).1))
  have eq (U : Finset V) (hU : U∈J.F) :
      remaining ((U∪D)∪A) (labelAfter (J.graph ω) (J.labels ω U)) =
      remaining ((U∪D)∪A) (labelAfter (J.graph η) (J.labels η U)) := by
    have off {x : V} (hx : x∈(U∪D)∪A) : x∉C := by
      rcases mem_union.mp hx with z|a
      · exact (mem_union.mp z).elim (fun h=>xc (J.subsets U hU h)) (fun h=>disjoint_left.mp w.dc h)
      · exact disjoint_left.mp w.ac a
    apply remaining_congr
    intro T sub x hx
    have out := off (mem_sdiff.mp hx).1
    unfold labelAfter
    rw [initial U x out]
    congr 1
    exact sum_congr rfl (fun _ hy=>edge out (off (sub hy)))
  constructor <;> rintro ⟨U,hU,bad⟩
  · exact ⟨U,hU,by rwa [←eq U hU]⟩
  · exact ⟨U,hU,by rwa [eq U hU]⟩

theorem parent_step (ω : Coord V→Bit) (fail : J.fails ω) :
    badScan J D A ω ∨ (w.child ω).fails (ChildSpec.childTape J A C D ω) := by
  obtain rfl : d=ord.toDecidableEq := Subsingleton.elim ..
  by_cases bad : badScan J D A ω
  · exact Or.inl bad
  right
  apply w.child_fails_of_parent ω _ fail
  intro U hU
  let S := (U∪D)∪A
  let b := labelAfter (J.graph ω) (J.labels ω U)
  have good : remaining S b∈family A ⌈sqrt (A.card:ℝ)⌉₊ := by
    by_contra h
    exact bad ⟨U,hU,h⟩
  exact ⟨remaining S b,good,b (state S b S.card),run _ _ _ _,terminal S b⟩

end
end NearlyEven.Scan
