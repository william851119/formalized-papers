import EvenDegeneracy.QueryRows
import EvenDegeneracy.Stars.PairedCoordinates
import VertexMinor.Subdivision

namespace VertexMinor.FreshEdges
open Finset SimpleGraph CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Edges of a rectangular array between disjoint classes are distinct unoriented edges. -/
def cross {A B : Finset V} (dis : Disjoint A B) : (A×B) ↪ Pair V where
  toFun e := pair e.1 e.2 (fun eq=>Finset.disjoint_left.mp dis e.1.prop (eq ▸ e.2.prop))
  inj' := by
    rintro ⟨a,b⟩ ⟨x,y⟩ h
    have eq : s(a.val,b.val)=s(x.val,y.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp eq with h|h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · exact (Finset.disjoint_left.mp dis a.prop (h.1 ▸ y.prop)).elim

variable (F : Finset V)
private def blockEdges : ((↥Fᶜ × ↥F) ⊕ Pair (↥Fᶜ)) ↪ Pair V := by
  let c := cross (A:=Fᶜ) (B:=F) disjoint_compl_left
  let i := EvenDegeneracy.Stars.internalEquiv Fᶜ
  have sep (a : ↥Fᶜ × ↥F) (b : Pair (↥Fᶜ)) : c a ≠ (i b).val := by
    intro eq
    have h := (i b).prop
    rw [←eq] at h
    have d : a.1.val≠a.2.val := fun he=>(mem_compl.mp a.1.prop) (he ▸ a.2.prop)
    have both := (EvenDegeneracy.Stars.edgeOf_internal _ _ d Fᶜ).mp h
    exact (mem_compl.mp both.2) a.2.prop
  refine ⟨Sum.elim c (fun b=>(i b).val),?_⟩
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (c.injective h)
  · exact (sep a b h).elim
  · exact (sep b a h.symm).elim
  · exact congrArg Sum.inr (i.injective (Subtype.ext h))

/-- The exposed cut rows and the still-unexposed edges in the complement of F. -/
def extract (G : SimpleGraph V) : (↥Fᶜ×↥F→Bit) × (Pair (↥Fᶜ)→Bit) :=
  (fun x=>encode G (blockEdges F (.inl x)),fun e=>encode G (blockEdges F (.inr e)))

theorem extract_law {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    push (graphLaw V p hp hq) (extract F)=independentPair (iidBits p hp hq (↥Fᶜ×↥F)) (iidBits p hp hq (Pair (↥Fᶜ))) := by
  let e := blockEdges F
  let f (x : Pair V→Bit) (i : (↥Fᶜ×↥F) ⊕ Pair (↥Fᶜ)) := x (e i)
  let g (x : ((↥Fᶜ×↥F) ⊕ Pair (↥Fᶜ))→Bit) := (x ∘ Sum.inl,x ∘ Sum.inr)
  rw [graphLaw,push_comp]
  have eq : extract F ∘ edgeCoordinates V=g ∘ f := by
    funext x
    have inv : encode ((edgeCoordinates V) x)=x := (edgeCoordinates V).left_inv x
    simp only [Function.comp_apply,extract,inv]
    rfl
  rw [eq,←push_comp]
  have law := iid_subvector p hp hq e
  change push _ f=_ at law
  rw [law]
  exact EvenDegeneracy.Stars.iid_sum_pair _ _ hp hq

theorem first_adj (G : SimpleGraph V) (a : ↥Fᶜ) (b : ↥F) :
    (extract F G).1 (a,b)=1 ↔ G.Adj a b := by
  change (if s(a.val,b.val)∈G.edgeSet then (1:Bit) else 0)=1 ↔ _
  simp

theorem second_adj (G : SimpleGraph V) (a b : ↥Fᶜ) (ne : a≠b) :
    (extract F G).2 (pair a b ne)=1 ↔ G.Adj a.val b.val := by
  change (if s(a.val,b.val)∈G.edgeSet then (1:Bit) else 0)=1 ↔ _
  simp

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem none_selected {p : ℝ} (hp : 0≤p) (hq : p≤1) (e : J ↪ I) :
    prob (iidBits p hp hq I) (fun z=>∀j,z (e j)≠1)=(1-p)^Fintype.card J := by
  let f (z : I→Bit) (j : J) := z (e j)
  have same (z : I→Bit) : (∀j,z (e j)≠1) ↔ f z=fun _=>0 := by
    constructor
    · intro h; funext j
      exact (bit_cases _).resolve_right (h j)
    · intro h j
      have := congrFun h j
      change z (e j)=0 at this
      simp [this]
  simp_rw [same]
  rw [←prob_push,show push _ f=_ from iid_subvector p hp hq e]
  simp [iidBits,bitMass]

/-- Reading disjoint Bernoulli rows gives independent copies of the same row law. -/
theorem rows_law {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    push (iidBits p hp hq (I×J)) (fun x i j => x (i,j)) = independentBlocks (fun _ : I=>iidBits p hp hq J) := by
  let e : (I×J→Bit) ≃ (I→J→Bit) := Equiv.curry I J Bit
  change push _ e=_
  apply Law.ext_mass
  intro y
  simp only [push_mass,Equiv.apply_eq_iff_eq_symm_apply,sum_ite_eq',mem_univ,if_true,iidBits,independentBlocks,
    Fintype.prod_prod_type]
  rfl

end
end VertexMinor.FreshEdges
