import EvenDegeneracy.Stars.Rectangles
import EvenDegeneracy.Stars.Noise
import EvenDegeneracy.Random.IndependentBlocks

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def edgeOf (v u : V) (h : v≠u) : Pair V := ⟨s(v,u),by simpa using h⟩

theorem edgeOf_star (v u a : V) (ne : v≠u) (S : Finset V) :
    edgeOf v u ne ∈ star a S ↔ (v=a ∧ u∈S) ∨ (u=a ∧ v∈S) := by
  change ((edgeOf v u ne)∈row a (·∈S)) ↔ _
  rw [mem_row]
  change (min v u=a ∧ max v u∈S) ∨ (max v u=a ∧ min v u∈S) ↔ _
  rcases le_total v u with le|le <;> simp [le,or_comm]

theorem edgeOf_cross (v u : V) (ne : v≠u) (A B : Finset V) :
    edgeOf v u ne ∈ cross A B ↔ (v∈A ∧ u∈B) ∨ (u∈A ∧ v∈B) := by
  rw [cross,mem_edges]
  change (min v u∈A ∧ max v u∈B) ∨ (min v u∈B ∧ max v u∈A) ↔ _
  rcases le_total v u with le|le <;> simp [le] <;> tauto

def rectangleMap {A B : Finset V} (disj : Disjoint A B) (z : A×B) : cross A B :=
  let h : z.1.val≠z.2.val := fun eq=>disjoint_left.mp disj z.1.prop (eq ▸ z.2.prop)
  ⟨edgeOf z.1 z.2 h,(edgeOf_cross ..).mpr (Or.inl ⟨z.1.prop,z.2.prop⟩)⟩

/-- The unrevealed bipartite rectangle uses each unordered pair exactly once. -/
def rectangleEquiv {A B : Finset V} (disj : Disjoint A B) : A×B ≃ cross A B := by
  apply Equiv.ofBijective (rectangleMap disj)
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have h := congrArg (fun z : cross A B => z.val.val) eq
    change s(a.val,b.val) = s(c.val,d.val) at h
    rcases Sym2.eq_iff.mp h with h|h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · exact False.elim (disjoint_left.mp disj a.prop (h.1 ▸ d.prop))
  · rintro ⟨⟨e,ne⟩,mem⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have diff : a≠b := by simpa using ne
      obtain h|h := (edgeOf_cross a b diff A B).mp mem
      · exact ⟨(⟨a,h.1⟩,⟨b,h.2⟩),rfl⟩
      · refine ⟨(⟨b,h.1⟩,⟨a,h.2⟩),Subtype.ext (Subtype.ext ?_)⟩
        exact Sym2.eq_swap

variable {J : Type*} [Fintype J]
def fullRows (A : J→Finset (Pair V)) (X : Pair V→Bit) (j : J) := parity X (A j)
def innerRows (T : Finset (Pair V)) (A : J→Finset (Pair V)) (X : T → Bit) (j : J) :=
  ∑e : T,if e.val∈A j then X e else 0
def outerRows (T : Finset (Pair V)) (A : J→Finset (Pair V)) (X : {i // i∉T}→Bit) (j : J) :=
  ∑e : {i // i∉T},if e.val∈A j then X e else 0

omit [Fintype J] in
theorem split_rows (T : Finset (Pair V)) (A : J→Finset (Pair V)) (X : Pair V→Bit) :
    outerRows T A (outside T X) + innerRows T A (inside T X)=fullRows A X := by
  funext j
  change _ + _ = parity X (A j)
  rw [add_comm]
  let f (e : Pair V) := if e∈A j then X e else 0
  have h := Fintype.sum_subtype_add_sum_subtype (fun e : Pair V => e∈T) f
  rw [show Subtype.fintype (fun i : Pair V=>i∈T)=Finset.Subtype.fintype T from Subsingleton.elim ..] at h
  exact h.trans (by simp [parity,f,sum_ite_mem])

def rectangleDegrees {A B : Type*} [Fintype A] [Fintype B] (x : A×B→Bit) : A⊕B→Bit :=
  Sum.elim (fun v=>∑u,x (v,u)) (fun u=>∑v,x (v,u))

/-- The restrictions of the parity observations to a complete bipartite
rectangle have the actual degree-vector law of an iid bipartite graph. -/
theorem rectangle_law {A B : Finset V} (disj : Disjoint A B)
    (rows : A⊕B → Finset (Pair V))
    (left : ∀v : A,rows (.inl v)∩cross A B=star v.val B)
    (right : ∀u : B,rows (.inr u)∩cross A B=star u.val A)
    (p : ℝ) (hp : 0≤p) (hq : p≤1) :
    push (iidBits p hp hq (cross A B)) (innerRows (cross A B) rows) =
    push (iidBits p hp hq (A×B)) rectangleDegrees := by
  let e := rectangleEquiv disj
  rw [←iid_relabel e.symm hp hq,push_comp]
  congr 1
  funext z j
  unfold innerRows
  rw [←e.sum_comp]
  have inL (v : A) (x : A×B) : (e x).val∈rows (.inl v) ↔ x.1=v := by
    have mem : (e x).val∈cross A B := (e x).prop
    have eq : (e x).val∈rows (.inl v) ↔ (e x).val∈star v.val B := by
      rw [←left,mem_inter,and_iff_left mem]
    rw [eq]
    change edgeOf x.1.val x.2.val (fun h=>disjoint_left.mp disj x.1.prop (h ▸ x.2.prop)) ∈ star v.val B ↔ _
    rw [edgeOf_star]
    have ne : x.2.val ≠ v.val := fun eq=>disjoint_left.mp disj v.prop (eq ▸ x.2.prop)
    simp [x.2.prop,ne]
  have inR (u : B) (x : A×B) : (e x).val∈rows (.inr u) ↔ x.2=u := by
    have mem : (e x).val∈cross A B := (e x).prop
    have eq : (e x).val∈rows (.inr u) ↔ (e x).val∈star u.val A := by
      rw [←right,mem_inter,and_iff_left mem]
    rw [eq]
    change edgeOf x.1.val x.2.val (fun h=>disjoint_left.mp disj x.1.prop (h ▸ x.2.prop)) ∈ star u.val A ↔ _
    rw [edgeOf_star]
    have ne : x.1.val ≠ u.val := fun eq=>disjoint_left.mp disj x.1.prop (eq ▸ u.prop)
    simp [x.1.prop,ne]
  cases j with
  | inl v =>
    simp only [inL,Fintype.sum_prod_type]
    rw [sum_comm]
    simp [rectangleDegrees]
  | inr u =>
    simp [inR,Fintype.sum_prod_type,rectangleDegrees]

end
end EvenDegeneracy.Stars
