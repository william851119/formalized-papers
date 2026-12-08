import EvenDegeneracy.Stars.Partial
import EvenDegeneracy.Random.Stars

namespace EvenDegeneracy.Stars
open Finset SimpleGraph Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem edgeOf_internal (v u : V) (ne : v≠u) (S : Finset V) :
    edgeOf v u ne∈internal S ↔ v∈S ∧ u∈S := by
  rw [internal,mem_edges]
  change min v u∈S ∧ max v u∈S ↔ _
  rcases le_total v u with le|le <;> simp [le,and_comm]

def extendPair (S : Finset V) (e : Pair S) : ↥(internal S) := by
  let z := e.val.map Subtype.val
  have nd : ¬z.IsDiag := by
    obtain ⟨e,ne⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      change ¬s(a.val,b.val).IsDiag
      simpa using (show a.val≠b.val from fun h=>ne (Sym2.mk_isDiag_iff.mpr (Subtype.ext h)))
  refine ⟨⟨z,nd⟩,?_⟩
  obtain ⟨e,ne⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    have diff : a.val≠b.val := fun h=>ne (Sym2.mk_isDiag_iff.mpr (Subtype.ext h))
    exact (edgeOf_internal a.val b.val diff S).mpr ⟨a.prop,b.prop⟩

/-- The unordered pairs of a vertex subset are the internal ambient pairs. -/
def internalEquiv (S : Finset V) : Pair S ≃ ↥(internal S) := by
  apply Equiv.ofBijective (extendPair S)
  constructor
  · intro a b h
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg (fun i : internal S=>i.val.val) h)
  · rintro ⟨⟨e,nd⟩,h⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ne : a≠b := by simpa using nd
      obtain ⟨ha,hb⟩ := (edgeOf_internal a b ne S).mp h
      exact ⟨edgeOf (⟨a,ha⟩ : S) ⟨b,hb⟩ (fun he=>ne (congrArg Subtype.val he)),rfl⟩

def decodeInside (S : Finset V) (z : internal S→Bit) : SimpleGraph (↥S) :=
  decode (fun e=>z (internalEquiv S e))

theorem decodeInside_eq (S : Finset V) (x : Pair V→Bit) :
    decodeInside S (inside (internal S) x)=(decode x).induce (S:Set V) := by
  ext a b
  by_cases eq : a=b
  · subst b; simp
  · let e := edgeOf a b eq
    let e' := edgeOf a.val b.val (fun h=>eq (Subtype.ext h))
    change e.val∈(decode (fun t=>inside (internal S) x (internalEquiv S t))).edgeSet ↔
      e'.val∈(decode x).edgeSet
    rw [decode_edge,decode_edge]
    rfl

theorem decodeInside_law (S : Finset V) (p : ℝ) (hp : 0≤p) (hq : p≤1) :
    push (iidBits p hp hq (internal S)) (decodeInside S)=graphLaw S p hp hq := by
  unfold graphLaw
  rw [←iid_relabel (internalEquiv S).symm hp hq,push_comp]
  rfl

theorem star_eq_random (v : V) (S : Finset V) : Stars.star v S=Random.star v S := by
  ext ⟨e,nd⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ne : a≠b := by simpa using nd
    change edgeOf a b ne∈Stars.star v S ↔ edgeOf a b ne∈Random.star v S
    rw [edgeOf_star,Random.mem_star]
    change _ ↔ ∃w∈S, s(a,b)=s(v,w)
    simp only [Sym2.eq_iff]
    grind

theorem parity_star_degree (S : Finset V) (x : Pair V→Bit) (v : V) :
    parity x (Stars.star v S)=(neighborCount (decode x) S v : Bit) := by
  rw [star_eq_random,←Random.edgeParity_star]
  have en : encode (decode x)=x := (edgeCoordinates V).left_inv x
  simp only [parity,Random.edgeParity,en]

theorem total_encoded (G : SimpleGraph V) : ∑e : Pair V,encode G e=(G.edgeFinset.card:Bit) := by
  let U := univ.filter (fun e : Pair V=>e.val∈G.edgeSet)
  have eq : U.map (Function.Embedding.subtype (fun e : Sym2 V=>¬e.IsDiag))=G.edgeFinset := by
    ext e
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_map.mp h
      exact mem_edgeFinset.mpr (mem_filter.mp ht).2
    · intro h
      have mem := mem_edgeFinset.mp h
      have nd : ¬e.IsDiag := fun hd=>G.not_mem_edgeSet_of_isDiag hd mem
      exact mem_map.mpr ⟨⟨e,nd⟩,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩
  rw [←eq,card_map]
  simp [U,encode,sum_boole]

theorem parity_internal_card (S : Finset V) (x : Pair V→Bit) :
    parity x (internal S)=((decodeInside S (inside (internal S) x)).edgeFinset.card:Bit) := by
  let f (e : Pair S) := x ((internalEquiv S e).val)
  have en : encode (decodeInside S (inside (internal S) x))=f := (edgeCoordinates S).left_inv f
  rw [←total_encoded,en]
  change ∑e∈internal S,x e=∑e : Pair S, x ((internalEquiv S e).val)
  exact (sum_attach _ x).symm.trans ((internalEquiv S).sum_comp (fun e=>x e.val)).symm

end
end EvenDegeneracy.Stars
