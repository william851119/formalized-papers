import EvenDegeneracy.Stars.GraphCoordinates
import EvenDegeneracy.Stars.SingleSide

namespace EvenDegeneracy.Stars
open Finset SimpleGraph Random CliquePowers.Entropy Filter Real
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def verticesOf (S A : Finset V) : Finset (↥S) := univ.filter (fun a=>a.val∈A)

theorem degree_induce (S : Finset V) (x : Pair V→Bit) (v : ↥S) :
    (neighborCount (decodeInside S (inside (internal S) x)) univ v:Bit)=parity x (Stars.star v.val S) := by
  rw [decodeInside_eq,parity_star_degree]
  congr 1
  unfold neighborCount
  apply card_bij' (fun a _=>a.val)
    (fun a ha=>(⟨a,(mem_filter.mp ha).1⟩ : ↥S)) <;> simp_all

private theorem inside_agrees (A : Finset V) (x y : Pair V→Bit) :
    inside (internal A) x=inside (internal A) y ↔
    ∀a∈A,∀b∈A,(decode x).Adj a b ↔ (decode y).Adj a b := by
  constructor
  · intro h a ha b hb
    by_cases eq : a=b
    · subst b; simp
    · let e := edgeOf a b eq
      change e.val∈(decode x).edgeSet ↔ e.val∈(decode y).edgeSet
      rw [decode_edge,decode_edge]
      have z := congrFun h ⟨e,(edgeOf_internal a b eq A).mpr ⟨ha,hb⟩⟩
      exact (show x e=y e from z) ▸ Iff.rfl
  · intro h
    funext ⟨⟨e,ne⟩,mem⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have nd : a≠b := by simpa using ne
      let t := edgeOf a b nd
      obtain ⟨ha,hb⟩ := (edgeOf_internal a b nd A).mp mem
      have adj := h a ha b hb
      change t.val∈(decode x).edgeSet ↔ t.val∈(decode y).edgeSet at adj
      rw [decode_edge,decode_edge] at adj
      change x t=y t
      rcases bit_cases (x t) with hx|hx <;> rcases bit_cases (y t) with hy|hy <;> simp_all

private theorem induced_agrees (A S : Finset V) (sub : A⊆S) (x y : Pair V→Bit) :
    (decodeInside S (inside (internal S) x)).induce ((verticesOf S A):Set (↥S))=
      (decodeInside S (inside (internal S) y)).induce ((verticesOf S A):Set (↥S)) ↔
      inside (internal A) x=inside (internal A) y := by
  rw [inside_agrees,decodeInside_eq,decodeInside_eq]
  constructor
  · intro h a ha b hb
    let a' : ↥(verticesOf S A) := ⟨⟨a,sub ha⟩,by simpa [verticesOf]⟩
    let b' : ↥(verticesOf S A) := ⟨⟨b,sub hb⟩,by simpa [verticesOf]⟩
    exact (congrFun (congrFun (SimpleGraph.ext_iff.mp h) a') b').to_iff
  · intro h
    ext a b
    exact h a.val.val (mem_filter.mp a.prop).2 b.val.val (mem_filter.mp b.prop).2

namespace Side
variable {s N : ℕ} (D : Side V s N) (η : ℕ)

def graphOutput (x : Pair V→Bit) : SimpleGraph (↥D.kept) :=
  decodeInside D.kept (D.residualGraph x)

def graphRevelation := Random.revealed (verticesOf D.kept (D.exposed η))

theorem graph_revelation_iff (x y : Pair V→Bit) :
    D.graphRevelation η (D.graphOutput x)=D.graphRevelation η (D.graphOutput y) ↔
    D.partialInfo η x=D.partialInfo η y := by
  let A := D.exposed η
  let S := D.kept
  have sub : A⊆S := inter_subset_left
  unfold graphRevelation Random.revealed graphOutput residualGraph partialInfo
  simp only [Prod.mk.injEq,degree_induce,←parity_internal_card]
  have degrees :
      (fun a : ↥(verticesOf S A)=>parity x (Stars.star a.val.val S)) =
      (fun a : ↥(verticesOf S A)=>parity y (Stars.star a.val.val S)) ↔
      (fun a : A=>parity x (Stars.star a.val S))=(fun a : A=>parity y (Stars.star a.val S)) := by
    constructor
    · intro h
      funext a
      exact congrFun h ⟨⟨a.val,sub a.prop⟩,mem_filter.mpr ⟨mem_univ _,a.prop⟩⟩
    · intro h
      funext a
      exact congrFun h ⟨a.val.val,(mem_filter.mp a.prop).2⟩
  rw [degrees,induced_agrees (D.exposed η) D.kept sub x y]

theorem graphOutput_law {p : ℝ} (hp : 0<p) (hq : p<1) :
    push (edgeLaw V p hp hq) D.graphOutput = graphLaw D.kept p hp.le hq.le := by
  change push _ ((decodeInside D.kept) ∘ inside (internal D.kept))=_
  rw [←push_comp]
  unfold edgeLaw
  rw [iid_inside,decodeInside_law]

theorem graphOutput_positive {p : ℝ} (hp : 0<p) (hq : p<1) (x : Pair V→Bit) :
    0<(graphLaw D.kept p hp.le hq.le).mass (D.graphOutput x) := by
  rw [←D.graphOutput_law hp hq]
  exact push_positive _ _ x (edgeLaw_positive p hp hq x)

theorem partial_graph_law {p : ℝ} (hp : 0<p) (hq : p<1) (x : Pair V→Bit) :
    push (D.selected p hp hq (D.partialInfo η) x) (decodeInside D.kept)=
      Random.partiallyRevealed p hp.le hq.le (verticesOf D.kept (D.exposed η))
        (D.graphRevelation η (D.graphOutput x))
        ((D.graphOutput_positive hp hq x).trans_le (mass_le_prob _ _ rfl)) := by
  let P := edgeLaw V p hp hq
  let pos := edgeLaw_positive p hp hq x
  have obs := atValue_congr P (f:=D.partialInfo η) (g:=D.graphRevelation η ∘ D.graphOutput)
    x pos (fun y=>(D.graph_revelation_iff η y x).symm)
  unfold selected
  rw [push_comp]
  change push (atValue P (D.partialInfo η) x pos) D.graphOutput=_
  rw [obs,atValue_push]
  have transport (P₁ P₂ : Law (SimpleGraph (↥D.kept))) (h : P₁=P₂)
      (a : 0<P₁.mass (D.graphOutput x)) (b : 0<P₂.mass (D.graphOutput x)) :
      atValue P₁ (D.graphRevelation η) (D.graphOutput x) a=
      atValue P₂ (D.graphRevelation η) (D.graphOutput x) b := by subst P₂; rfl
  exact transport _ _ (D.graphOutput_law hp hq) _ (D.graphOutput_positive hp hq x)

/-- The graph-valued version of Lemma 5.7 identifies the comparison law with
Definition 2.1 on the surviving vertex set. -/
theorem lemma5_7_graph {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, ∀ (W : Type*) [Fintype W] [LinearOrder W] {s' N' : ℕ}
      (E : Side W s' N'), s'≤N' → 2*η≤N' → η≤(E.rightOutside η).card →
      (Fintype.card W:ℝ)≤exp ((η:ℝ)*(pStar p)^2/10) → ∀ x : Pair W→Bit,
      Close (4*exp (-(η:ℝ)*(pStar p)^2/30))
        (push (E.selected p hp hq (E.rawInfo η) x) (decodeInside E.kept))
        (Random.partiallyRevealed p hp.le hq.le (verticesOf E.kept (E.exposed η))
          (E.graphRevelation η (E.graphOutput x))
          ((E.graphOutput_positive hp hq x).trans_le (mass_le_prob _ _ rfl))) := by
  filter_upwards [lemma5_7 hp hq,eventually_small_error hp hq] with η bound small W _ _ s' N' E sn sep width cap x
  rw [←E.partial_graph_law η hp hq x]
  exact Random.push_close _ _ _ (by linarith) (bound W E sn sep width cap x)

end Side
end
end EvenDegeneracy.Stars
