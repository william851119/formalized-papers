import EvenDegeneracy.PrefixRecord

namespace EvenDegeneracy.UW.Prefix
open Finset Real Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)
variable (A P : Finset V) {p : ℝ} (hp : 0≤p) (hq : p≤1)

theorem record_law (covers : ∀u∈F.targets,u∈P) (aP : A⊆P)
    (initial : 0<prob (graphLaw V p hp hq) (fun G => revealed A G=revealed A F.G))
    (pos : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P)) :
    ∃ live : 0<prob (iidBits p hp hq (Pair V)) (fun x => F.sameRecord A P (decode x)),
      condition (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P) pos=
        push (condition (iidBits p hp hq (Pair V)) (fun x => F.sameRecord A P (decode x)) live) decode := by
  obtain ⟨live0,h⟩ := condition_refinement (graphLaw V p hp hq) _ (F.sameRecord A P) initial pos
    (F.readout_reveals A P covers aP)
  have live : 0<prob (iidBits p hp hq (Pair V)) (fun x => F.sameRecord A P (decode x)) := by
    rw [graphLaw,prob_after_push] at live0
    exact live0
  exact ⟨live,h.trans (push_condition_on _ decode _ live).symm⟩

/-- Claim 4.8 on the partially revealed graph, conditional on the adaptive
observation of its prior successful rounds. -/
theorem claim4_8 (covers : ∀v∈F.targets,v∈P) (aP : A⊆P) (disj : Disjoint P F.W)
    (u : V) (new : u∉P) (off : u∉F.W) (small : F.queryError false (insert u P) p<1/2)
    (initial : 0<prob (graphLaw V p hp hq) (fun G => revealed A G=revealed A F.G))
    (pos : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P)) (d : Bit) :
    prob (condition (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P) pos)
      (fun G => edgeParity G (star u F.left)=d) ≤ (1-2*F.queryError false (insert u P) p)⁻¹/2 := by
  obtain ⟨live,law⟩ := F.record_law A P hp hq covers aP initial pos
  rw [law,prob_after_push]
  obtain ⟨raw,old,cond⟩ := split_cell _ _ _ _ (F.pivot_record A P covers u new) live
  rw [cond]
  have dp : Disjoint (insert u P) F.W := disjoint_insert_left.mpr ⟨off,disj⟩
  exact F.next_pivot A (insert u P) (disj.mono_left aP) dp ⟨u,mem_insert_self ..⟩ (fun h => new (aP h))
    (fun h => new (covers u h)) hp hq small _ raw _ old d

/-- Claim 4.10. A previously observed successful prefix can fail in the next
round only when no member of the active block passes both tests. The record
may already contain the new pivot's parity. -/
theorem claim4_10 (covers : ∀v∈F.targets,v∈P) (aP : A⊆P) (disj : Disjoint P F.W)
    (u : V) (off : u∉F.W) (alive : u∈F.left) (small : F.queryError true P p<1/2)
    (initial : 0<prob (graphLaw V p hp hq) (fun G => revealed A G=revealed A F.G))
    (pos : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P)) :
    prob (condition (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P) pos)
      (fun G => (round G F.B F.hs F.left F.order.length u).move=.failed) ≤
        ((1-2*F.queryError true P p)⁻¹*(1-2*F.queryError true P p)⁻¹)*(1-p/2)^F.current.card := by
  obtain ⟨live,law⟩ := F.record_law A P hp hq covers aP initial pos
  rw [law,prob_after_push]
  obtain ⟨raw,old,cond⟩ := split_cell _ _ _ _ (F.visit_record A P covers) live
  rw [cond]
  exact F.next_helper A P (disj.mono_left aP) disj u off alive hp hq small _ raw _ old

end
end EvenDegeneracy.UW.Prefix
