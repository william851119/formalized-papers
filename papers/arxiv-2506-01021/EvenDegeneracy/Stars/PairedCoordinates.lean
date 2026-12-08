import EvenDegeneracy.Stars.TotalObservation
import EvenDegeneracy.PairedSides

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def sideBits (S : Finset V) (x : Pair V→Bit) (e : Pair S) := x (internalEquiv S e).val

def interior (B C : Finset V) := internal B ∪ internal C

theorem disjoint_internal {B C : Finset V} (d : Disjoint B C) : Disjoint (internal B) (internal C) := by
  apply disjoint_left.mpr
  intro e hb hc
  exact disjoint_left.mp d (mem_edges.mp hb).1 (mem_edges.mp hc).1

def unionMap (B C : Finset V) : Pair B ⊕ Pair C → ↥(interior B C) :=
  Sum.elim (fun e=>⟨(internalEquiv B e).val,mem_union_left _ (internalEquiv B e).prop⟩)
    (fun e=>⟨(internalEquiv C e).val,mem_union_right _ (internalEquiv C e).prop⟩)

def unionEquiv {B C : Finset V} (d : Disjoint B C) : Pair B ⊕ Pair C ≃ ↥(interior B C) := by
  apply Equiv.ofBijective (unionMap B C)
  constructor
  · intro i j eq
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact congrArg Sum.inl ((internalEquiv B).injective (Subtype.ext (congrArg (fun a : interior B C=>a.val) eq)))
      | inr j =>
        have same : (internalEquiv B i).val=(internalEquiv C j).val := congrArg Subtype.val eq
        exact False.elim (disjoint_left.mp (disjoint_internal d) (internalEquiv B i).prop (same ▸ (internalEquiv C j).prop))
    | inr i =>
      cases j with
      | inr j =>
        exact congrArg Sum.inr ((internalEquiv C).injective (Subtype.ext (congrArg (fun a : interior B C=>a.val) eq)))
      | inl j =>
        have same : (internalEquiv C i).val=(internalEquiv B j).val := congrArg Subtype.val eq
        exact False.elim (disjoint_left.mp (disjoint_internal d) (internalEquiv B j).prop (same ▸ (internalEquiv C i).prop))
  · intro t
    rcases mem_union.mp t.prop with h|h
    · obtain ⟨j,hj⟩ := (internalEquiv B).surjective ⟨t.val,h⟩
      exact ⟨.inl j,Subtype.ext (congrArg (fun a : internal B=>a.val) hj)⟩
    · obtain ⟨j,hj⟩ := (internalEquiv C).surjective ⟨t.val,h⟩
      exact ⟨.inr j,Subtype.ext (congrArg (fun a : internal C=>a.val) hj)⟩

theorem independent_map_pair {X Y U W : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype W]
    (P : Law X) (Q : Law Y) (f : X→U) (g : Y→W) :
    push (independentPair P Q) (Prod.map f g)=independentPair (push P f) (push Q g) := by
  apply Law.ext_mass
  rintro ⟨u,w⟩
  simp only [push_mass,independentPair,Fintype.sum_prod_type,Prod.map_apply,Prod.mk.injEq,sum_mul,mul_sum]
  rw [sum_comm (s:=(univ : Finset Y))]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : f x=u <;> by_cases k : g y=w <;> simp [h,k]

theorem iid_sum_pair (L R : Type*) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    push (iidBits p hp hq (L⊕R)) (fun z=>(z ∘ Sum.inl,z ∘ Sum.inr))=
      independentPair (iidBits p hp hq L) (iidBits p hp hq R) := by
  let e : ((L⊕R)→Bit) ≃ (L→Bit)×(R→Bit) := Equiv.sumArrowEquivProdArrow L R Bit
  change push _ e=_
  apply Law.ext_mass
  rintro ⟨l,r⟩
  simp only [push_mass,Equiv.apply_eq_iff_eq_symm_apply,sum_ite_eq',mem_univ,if_true,iidBits,
    independentPair,Fintype.prod_sum_type]
  rfl

def pairedBits (B C : Finset V) (x : Pair V→Bit) := (sideBits B x,sideBits C x)

/-- Fixing every exterior edge leaves both complete induced edge arrays
independent, with their original Bernoulli product laws. -/
theorem after_exterior {B C : Finset V} (d : Disjoint B C) {p : ℝ} (hp : 0<p) (hq : p<1)
    (x : Pair V→Bit) :
    push (atValue (edgeLaw V p hp hq) (outside (interior B C)) x (edgeLaw_positive p hp hq x))
      (pairedBits B C) = independentPair (edgeLaw B p hp hq) (edgeLaw C p hp hq) := by
  let S := interior B C
  let e := unionEquiv d
  let f (z : S→Bit) (i : Pair B⊕Pair C) := z (e i)
  let g (z : Pair B⊕Pair C→Bit) := (z ∘ Sum.inl,z ∘ Sum.inr)
  let P := edgeLaw V p hp hq
  let pos := edgeLaw_positive p hp hq x
  have live := pos.trans_le (mass_le_prob P (fun o=>outside S o=outside S x) rfl)
  have inner : push (atValue P (outside S) x pos) (inside S)=iidBits p hp.le hq.le S :=
    (conditioned_split p hp.le hq.le S (fun z=>z=outside S x) live).2
  change push _ (g ∘ f ∘ inside S)=_
  rw [←push_comp,←push_comp,inner]
  have h : push (iidBits p hp.le hq.le S) f=iidBits p hp.le hq.le (Pair B⊕Pair C) :=
    iid_relabel e.symm hp.le hq.le
  rw [h]
  exact iid_sum_pair _ _ hp.le hq.le

end
end EvenDegeneracy.Stars
