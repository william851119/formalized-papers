import NearlyEven.Instance
import NearlyEven.ConditionalBits
import EvenDegeneracy.UWRestrict

namespace NearlyEven.Scan
open Finset EvenDegeneracy EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ}

/-- Only labels on A and edges from A to the scan vertices are needed fresh. -/
def freshCoords (A S : Finset V) : Finset (Coord V) :=
  (between A S).map Function.Embedding.inl ∪ A.map Function.Embedding.inr

omit [Fintype V] in
@[simp] theorem fresh_edge (A S : Finset V) (e : Pair V) :
    Sum.inl e ∈ freshCoords A S ↔ e∈between A S := by simp [freshCoords]

omit [Fintype V] in
@[simp] theorem fresh_vertex (A S : Finset V) (v : V) :
    Sum.inr v ∈ freshCoords A S ↔ v∈A := by simp [freshCoords]

variable (J : Instance V p n)

def observe (U : Finset V) (ω : Coord V→Bit) : Coord V→Bit :=
  Sum.elim (encode (J.graph ω)) (J.labels ω U)

theorem encode_graph (ω : Coord V→Bit) (e : Pair V) :
    encode (J.graph ω) e = if e∈potentialWithin J.X then encode J.base e else ω (.inl e) := by
  obtain ⟨e,nd⟩ := e
  induction e using Sym2.inductionOn with
  | _ x y =>
    let e : Pair V := ⟨s(x,y),nd⟩
    have fixed : e∈potentialWithin J.X ↔ x∈J.X ∧ y∈J.X := by
      rw [potentialWithin,UW.pair_between_iff _ (rfl : e.val=s(x,y))]
      tauto
    have read : encode (decode (fun b=>ω (.inl b))) e=ω (.inl e) :=
      congrFun ((edgeCoordinates V).left_inv (fun b=>ω (.inl b))) e
    have same (G H : SimpleGraph V) (h : G.Adj x y ↔ H.Adj x y) : encode G e=encode H e := by
      unfold encode
      by_cases edge : G.Adj x y
      · exact (if_pos (show e.val∈G.edgeSet from edge)).trans
          (if_pos (show e.val∈H.edgeSet from h.mp edge)).symm
      · exact (if_neg (show e.val∉G.edgeSet from edge)).trans
          (if_neg (show e.val∉H.edgeSet from fun hit=>edge (h.mpr hit))).symm
    change encode (J.graph ω) e = if e∈potentialWithin J.X then _ else _
    by_cases both : x∈J.X ∧ y∈J.X
    · rw [if_pos (fixed.mpr both)]
      apply same
      change (if x∈J.X ∧ y∈J.X then _ else _) ↔ _
      simp [both]
    · rw [if_neg (fun h=>both (fixed.mp h)),←read]
      apply same
      change (if x∈J.X ∧ y∈J.X then _ else _) ↔ _
      simp [both]

theorem edge_agrees_of_outside {A S : Finset V} {u v : V} (out : v∉S) (sub : A⊆S)
    {ω η : Coord V→Bit} (same : ∀ c,c∉freshCoords A S → ω c=η c) :
    edgeBit (J.graph ω) u v = edgeBit (J.graph η) u v := by
  by_cases ne : u=v
  · subst v; simp
  let e := pair u v ne
  change encode (J.graph ω) e=encode (J.graph η) e
  rw [encode_graph,encode_graph]
  split
  · rfl
  · apply same
    rw [fresh_edge,UW.pair_between_iff e (rfl : e.val=s(u,v))]
    exact fun h=>h.elim (fun a=>out a.2) (fun a=>out (sub a.1))

def priorParity (U : Finset V) (ω : Coord V→Bit) (v : V) :=
  ∑w∈J.X\U,edgeBit (J.graph ω) v w

theorem priorParity_fixed {A S U : Finset V} (sub : A⊆S) (off : Disjoint (J.X\U) S)
    {ω η : Coord V→Bit} (same : ∀ c,c∉freshCoords A S → ω c=η c) (v : V) :
    priorParity J U ω v=priorParity J U η v :=
  sum_congr rfl (fun _ hw=>edge_agrees_of_outside J (fun h=>disjoint_left.mp off hw h) sub same)

theorem observed_row {A S U : Finset V} (sub : A⊆S) (away : Disjoint A J.X) (ux : U⊆J.X)
    (off : Disjoint (J.X\U) S) (v : {c : Coord V // c∉freshCoords A S}→Bit) :
    let T := freshCoords A S
    let base := merge T (fun _=>0) v
    let b (i : {i : Coord V // i∉T}) := observe J U base i
    let s : Coord V→Bit := Sum.elim (fun _=>0) (priorParity J U base)
    ∀ u,observe J U (merge T u v)=merge T (fun i=>u i+s i) b := by
  intro T base b s u
  let ω := merge T u v
  have same (i) (notin : i∉T) : ω i=base i := by simp [ω,base,merge,notin]
  have fixed := priorParity_fixed J sub off same
  funext i
  by_cases inside : i∈T
  · rw [show merge T (fun i=>u i+s i) b i=u ⟨i,inside⟩+s i from merge_inside T _ _ ⟨i,inside⟩]
    cases i with
    | inl e =>
      have fresh := (fresh_edge ..).mp inside
      have old : e∉potentialWithin J.X := by
        obtain ⟨a,ha,w,_,eq⟩ := (mem_between ..).mp fresh
        rw [potentialWithin,UW.pair_between_iff _ eq]
        exact fun h=>h.elim (fun z=>disjoint_left.mp away ha z.1) (fun z=>disjoint_left.mp away ha z.2)
      change encode (J.graph ω) e = _+0
      rw [encode_graph,if_neg old,add_zero]
      exact merge_inside T u v ⟨_,inside⟩
    | inr x =>
      have ax := (fresh_vertex ..).mp inside
      have nu : x∉U := fun h=>disjoint_left.mp away ax (ux h)
      change J.labels ω U x = _ + priorParity J U base x
      unfold Instance.labels labelAfter
      rw [if_neg nu]
      change ω (.inr x) + priorParity J U ω x=_
      rw [fixed x,show ω (.inr x)=u ⟨_,inside⟩ from merge_inside T u v ⟨_,inside⟩]
  · rw [merge_outside T _ b _ inside]
    cases i with
    | inl e =>
      change encode (J.graph ω) e = encode (J.graph base) e
      rw [encode_graph,encode_graph,same _ inside]
    | inr x =>
      change J.labels ω U x=J.labels base U x
      unfold Instance.labels
      split
      · rfl
      · change ω (.inr x)+priorParity J U ω x=base (.inr x)+priorParity J U base x
        rw [fixed x,same _ inside]

end
end NearlyEven.Scan
