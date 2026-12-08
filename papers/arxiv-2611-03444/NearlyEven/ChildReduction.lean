import NearlyEven.ChildGraph
import NearlyEven.Reserve

namespace NearlyEven.ChildSpec
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ}
variable {J : Instance V p n} {A C D : Finset V} {F : Finset (Finset V)} (s : ChildSpec J A C D F)

include s in
theorem reserved_label (ω : Coord V→Bit) {U R : Finset V} (ux : U⊆J.X)
    (ra : R⊆A) {final} (run : Run (J.graph ω) ((U∪D)∪A) (J.labels ω U) R final) :
    ∀w∈C,final w=ω (.inr w)+shift J D ω w+∑x∈A\R,edgeBit (J.graph ω) w x := by
  intro w wc
  have aIn : A⊆J.B := fun _ h=>s.inB (mem_union_left _ h)
  have dIn : D⊆J.B := s.dIn
  have ud : Disjoint U D := J.disjoint.mono ux dIn
  have ua : Disjoint U A := J.disjoint.mono ux aIn
  have uda : Disjoint (U∪D) A := disjoint_union_left.mpr ⟨ua,s.ad.symm⟩
  have diff : ((U∪D)∪A)\R=(U∪D)∪(A\R) := by
    ext v
    have off (h : v∈U∪D) : v∉R := fun hr=>disjoint_left.mp uda h (ra hr)
    simp only [mem_sdiff,mem_union] at *
    tauto
  have wx : w∉J.X := fun h=>disjoint_left.mp J.disjoint h (s.inB (mem_union_right _ wc))
  have eq : (J.X\U)∪U=J.X := sdiff_union_of_subset ux
  have sumX := congrArg (fun S : Finset V=>∑x∈S,edgeBit (J.graph ω) w x) eq
  rw [sum_union disjoint_sdiff_self_left] at sumX
  rw [run.labels,diff]
  simp only [labelAfter,Instance.labels,if_neg (fun h=>wx (ux h)),shift,
    sum_union (uda.mono_right sdiff_subset),sum_union ud,sum_union (J.disjoint.mono_right dIn)]
  rw [←sumX]
  ac_rfl

include s in
private theorem child_label (ω : Coord V→Bit) {R : Finset V} (ra : R⊆A) (v : ↥(A∪C)) (vc : v.val∈C) :
    (s.child ω).labels (childTape J A C D ω) (pull (A∪C) R) v =
      ω (.inr v.val)+shift J D ω v.val+∑x∈A\R,edgeBit (J.graph ω) v.val x := by
  have outside : v∉pull (A∪C) R := fun h=>disjoint_left.mp s.ac (ra (mem_pull.mp h)) vc
  change (if v∈pull (A∪C) R then _ else
    labelAfter _ _ (pull (A∪C) A\pull (A∪C) R) v)=_
  rw [if_neg outside,pull_sdiff]
  unfold labelAfter
  rw [s.child_graph ω]
  simp only [childTape,Sum.elim_inr,if_pos vc]
  congr 1
  exact sum_pull (T:=A∪C) (sdiff_subset.trans subset_union_left) (edgeBit (J.graph ω) v.val)

/-- The deterministic implication in Lemma 2.2 for a chosen reserved block.
A single successful scan for each old leftover suffices for this block. -/
theorem child_fails_of_parent (ω : Coord V→Bit) (scans : ∀U∈J.F,∃R∈F,∃final,
    Run (J.graph ω) ((U∪D)∪A) (J.labels ω U) R final ∧ ∀v∈R, final v=1)
    (parent : J.fails ω) : (s.child ω).fails (childTape J A C D ω) := by
  obtain ⟨U,hU,even,blocked⟩ := parent
  obtain ⟨R,hR,final,run,ones⟩ := scans U hU
  let T := A∪C
  let e : ↥T ↪ V := Function.Embedding.subtype (·∈T)
  let L := (s.child ω).labels (childTape J A C D ω) (pull T R)
  let H := (s.child ω).graph (childTape J A C D ω)
  have adj (u v : ↥T) : H.Adj u v ↔ (J.graph ω).Adj (e u) (e v) := by
    change ((s.child ω).graph (childTape J A C D ω)).Adj u v ↔ _
    rw [child_graph]; rfl
  have ux := J.subsets U hU
  have ra := s.subsets R hR
  have optional : Disjoint ((U∪D)∪A) C := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨J.disjoint.mono ux (fun _ hc=>s.inB (mem_union_right _ hc)),s.dc⟩,s.ac⟩
  have all : ((U∪D)∪A)∪C=U∪J.B := by rw [←s.partition]; ac_rfl
  have first := run.reserve optional
  rw [all] at first
  let live := pull T R∪pull T C
  have carried : live.map e=R∪C := by
    rw [show live.map e=(pull T R).map e∪(pull T C).map e from map_union ..,
      map_pull (ra.trans subset_union_left),map_pull subset_union_right]
  have labels : ∀v∈live,L v=final (e v) := by
    intro v hv
    by_cases hr : v.val∈R
    · change L v=final v.val
      rw [ones _ hr]
      change (if v∈pull T R then _ else _)=_
      rw [if_pos (mem_pull.mpr hr)]
    · have vc : v.val∈C := mem_pull.mp ((mem_union.mp hv).resolve_left (fun h=>hr (mem_pull.mp h)))
      exact (s.child_label ω ra v vc).trans (s.reserved_label ω ux ra run _ vc).symm
  refine ⟨pull T R,mem_image_of_mem _ hR,?_,?_⟩
  · change stateParity H live L=0
    rw [Prefix.map_parity e (J.graph ω) H adj live L final labels,carried,←first.parity]
    exact even
  · rintro ⟨out,rest⟩
    apply blocked
    apply first.finished
    obtain ⟨out',done⟩ := Prefix.map_run e (J.graph ω) H adj (S:=live) (L:=final) rest labels
    rw [carried,map_empty] at done
    exact ⟨out',done⟩

end
end NearlyEven.ChildSpec
