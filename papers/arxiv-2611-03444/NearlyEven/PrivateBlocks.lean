import NearlyEven.BlockPartition
import NearlyEven.ScanObservation

namespace NearlyEven
open Finset EvenDegeneracy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V]

def privateBlock (A C : Finset V) : Finset (Coord V) := Scan.freshCoords C (A∪C)
def privateUnion {b : ℕ} (A : Finset V) (C : Fin b→Finset V) := univ.biUnion (fun i=>privateBlock A (C i))

@[simp] theorem private_bit {A C : Finset V} {v : V} :
    Sum.inr v∈privateBlock A C ↔ v∈C := Scan.fresh_vertex ..

theorem private_edge {A C : Finset V} (e : Pair V) {u v : V} (pairEq : e.val=s(u,v)) :
    Sum.inl e∈privateBlock A C ↔
      (u∈C ∧ v∈A∪C) ∨ (v∈C ∧ u∈A∪C) :=
  (Scan.fresh_edge ..).trans (UW.pair_between_iff _ pairEq _ _)

namespace BlockPartition
variable {B A X : Finset V} {s b m : ℕ} (D : BlockPartition B s b m)

def other (i : Fin b) := (univ.erase i).biUnion D.block

@[simp] theorem mem_other {i : Fin b} {v : V} :
    v∈D.other i ↔ ∃j,j≠i ∧ v∈D.block j := by simp [other]

theorem other_spec (i : Fin b) : Disjoint D.A (D.other i) ∧ Disjoint (D.other i) (D.block i) ∧
    (D.other i∪D.A)∪D.block i=B := by
  refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_,?_⟩
  · intro v h other; obtain ⟨j,_,hj⟩ := D.mem_other.mp other
    exact disjoint_left.mp (D.A_disjoint j) h hj
  · intro v other hi; obtain ⟨j,ji,hj⟩ := D.mem_other.mp other
    exact disjoint_left.mp (D.disjoint j i ji) hj hi
  · ext v
    conv_rhs => rw [←D.cover]
    simp only [mem_union,mem_other,mem_biUnion,mem_univ,true_and]
    grind

theorem private_disjoint : Pairwise fun i j=>Disjoint (privateBlock D.A (D.block i)) (privateBlock D.A (D.block j)) := by
  intro i j ne
  apply disjoint_left.mpr
  rintro (⟨e,nd⟩|v)
  · induction e using Sym2.inductionOn with
    | _ v w =>
      rw [private_edge ⟨s(v,w),nd⟩ rfl,private_edge ⟨s(v,w),nd⟩ rfl]
      simp only [mem_union]
      have apart := disjoint_left.mp (D.disjoint i j ne)
      have ia := disjoint_left.mp (D.A_disjoint i)
      have ja := disjoint_left.mp (D.A_disjoint j)
      grind
  · exact fun a b=>disjoint_left.mp (D.disjoint i j ne) (private_bit.mp a) (private_bit.mp b)

theorem block_in_private (i : Fin b) : privateBlock D.A (D.block i)⊆privateUnion D.A D.block :=
  subset_biUnion_of_mem (fun j=>privateBlock D.A (D.block j)) (mem_univ i)

theorem private_A_bit {v : V} (hv : v∈D.A) : Sum.inr v∉privateUnion D.A D.block := by
  intro h; obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (D.A_disjoint j) hv (private_bit.mp hj)

theorem private_AA (e : Pair V) {u v : V} (eq : e.val=s(u,v)) (hu : u∈D.A) (hv : v∈D.A) :
    Sum.inl e∉privateUnion D.A D.block := by
  intro h; obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  rcases (private_edge e eq).mp hj with h|h
  · exact disjoint_left.mp (D.A_disjoint j) hu h.1
  · exact disjoint_left.mp (D.A_disjoint j) hv h.1

theorem private_XB (dis : Disjoint X B) (e : Pair V) {u v : V} (eq : e.val=s(u,v)) (hu : u∈X) :
    Sum.inl e∉privateUnion D.A D.block := by
  have off : u∉B := disjoint_left.mp dis hu
  intro h; obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  rcases (private_edge e eq).mp hj with h|h
  · exact off (D.block_subset j h.1)
  · exact off ((union_subset D.A_subset (D.block_subset j)) h.2)

theorem private_cross (e : Pair V) {i j : Fin b} (ne : i≠j) {u v : V} (eq : e.val=s(u,v))
    (hu : u∈D.block i) (hv : v∈D.block j) : Sum.inl e∉privateUnion D.A D.block := by
  intro h; obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
  have uniq : ∀ {x y : Fin b} {w},w∈D.block x → w∈D.block y → x=y :=
    fun hx hy=>by by_contra diff; exact disjoint_left.mp (D.disjoint _ _ diff) hx hy
  have ua : u∉D.A := fun h=>disjoint_left.mp (D.A_disjoint i) h hu
  have va : v∉D.A := fun h=>disjoint_left.mp (D.A_disjoint j) h hv
  rcases (private_edge e eq).mp hk with h|h
  · exact ne ((uniq hu h.1).trans (uniq hv ((mem_union.mp h.2).resolve_left va)).symm)
  · exact ne ((uniq hu ((mem_union.mp h.2).resolve_left ua)).trans (uniq hv h.1).symm)

theorem private_X_bit (dis : Disjoint X B) {v : V} (hv : v∈X) : Sum.inr v∉privateUnion D.A D.block := by
  intro h; obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  exact disjoint_left.mp dis hv (D.block_subset j (private_bit.mp hj))

end BlockPartition
end
end NearlyEven
