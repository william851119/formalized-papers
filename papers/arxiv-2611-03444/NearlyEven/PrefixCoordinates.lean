import NearlyEven.Instance
import EvenDegeneracy.Stars.GraphCoordinates
import EvenDegeneracy.QueryRows

namespace NearlyEven.Prefix
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]

def remaining (a b : V) : Finset V := univ \ {a,b}
def firstStar (a : V) := star a (univ : Finset V)

@[simp] theorem mem_remaining {a b v : V} : v∈remaining a b ↔ v≠a ∧ v≠b := by
  simp [remaining]

theorem remaining_card {a b : V} (ne : a≠b) :
    (remaining a b).card=Fintype.card V-2 := by simp [remaining,card_sdiff_of_subset,ne]

def firstEdge (a v : V) (ne : a≠v) : firstStar a :=
  ⟨pair a v ne,(mem_star ..).mpr ⟨v,mem_univ _,rfl⟩⟩

theorem firstEdge_surjective (a : V) (e : firstStar a) :
    ∃v,∃ne : a≠v,firstEdge a v ne=e := by
  obtain ⟨v,_,eq⟩ := (mem_star ..).mp e.prop
  have ne : a≠v := by rintro rfl; exact e.val.prop (eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
  exact ⟨v,ne,Subtype.ext (Subtype.ext eq.symm)⟩

theorem outside_pair {a u v : V} (diff : u≠v) (au : a≠u) (av : a≠v) :
    pair u v diff∉firstStar a := by
  rintro h
  obtain ⟨w,_,eq⟩ := (mem_star ..).mp h
  rcases Sym2.eq_iff.mp eq with h|h
  · exact au h.1.symm
  · exact av h.2.symm

/-- After revealing the star at a, each internal edge of the remainder and
each edge from b to that remainder is a separate, still unexposed coordinate. -/
def freshCoordinates {a b : V} (ab : a≠b) :
    Coord ↥(remaining a b) ↪ {e : Pair V // e∉firstStar a} := by
  let S := remaining a b
  let inner (e : Pair S) := (EvenDegeneracy.Stars.internalEquiv S e).val
  have inner_out (e : Pair S) : inner e∉firstStar a := by
    obtain ⟨e,nd⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact outside_pair (fun h=>nd (Sym2.mk_isDiag_iff.mpr (Subtype.ext h)))
        (mem_remaining.mp x.prop).1.symm (mem_remaining.mp y.prop).1.symm
  let spoke (v : S) := pair b v.val (mem_remaining.mp v.prop).2.symm
  have spoke_out (v : S) : spoke v∉firstStar a := outside_pair _ ab (mem_remaining.mp v.prop).1.symm
  have apart (v : S) : spoke v∉EvenDegeneracy.Stars.internal S := by
    change EvenDegeneracy.Stars.edgeOf b v.val (mem_remaining.mp v.prop).2.symm ∉_
    rw [EvenDegeneracy.Stars.edgeOf_internal]
    simp [S]
  refine ⟨Sum.elim (fun e=>⟨inner e,inner_out e⟩) (fun v=>⟨spoke v,spoke_out v⟩),?_⟩
  intro x y eq
  have h := congrArg Subtype.val eq
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl ((EvenDegeneracy.Stars.internalEquiv S).injective (Subtype.ext h))
    | inr y =>
      change inner x=spoke y at h
      exact (apart y (h ▸ (EvenDegeneracy.Stars.internalEquiv S x).prop)).elim
  | inr x =>
    cases y with
    | inl y =>
      change spoke x=inner y at h
      exact (apart x (h.symm ▸ (EvenDegeneracy.Stars.internalEquiv S y).prop)).elim
    | inr y =>
      have eq := Sym2.eq_iff.mp (congrArg Subtype.val h)
      exact congrArg Sum.inr (Subtype.ext (eq.elim And.right (fun z=>z.2.trans z.1)))

theorem fresh_inner {a b : V} (ab : a≠b) (e : Pair (remaining a b)) :
    (freshCoordinates ab (.inl e)).val=(EvenDegeneracy.Stars.internalEquiv (remaining a b) e).val := rfl

theorem fresh_spoke {a b : V} (ab : a≠b) (v : remaining a b) :
    (freshCoordinates ab (.inr v)).val=pair b v.val (mem_remaining.mp v.prop).2.symm := rfl

end
end NearlyEven.Prefix
