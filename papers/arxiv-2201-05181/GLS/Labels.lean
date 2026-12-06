import GLS.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-! The orderings of an unlabelled t-element leaf set are the t! labels in (1)–(4). -/

namespace GLS
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def tupleLeaves {t : ℕ} (f : Fin t ↪ V) : Finset V := univ.map f

/-- A genuine tuple consists of its first entry and its ordered, pairwise distinct leaves. -/
def labelledTuples (t : ℕ) (family : V → Finset (Finset V)) : Finset (V × (Fin t ↪ V)) :=
  univ.filter (fun z => tupleLeaves z.2 ∈ family z.1)

private def enumerateLeaves {t : ℕ} (S : Finset V) :
    (Fin t ≃ ↥S) ≃ {f : Fin t ↪ V // tupleLeaves f = S} where
  toFun e := ⟨e.toEmbedding.trans (Function.Embedding.subtype (·∈S)),by
    ext v
    simp only [tupleLeaves,mem_map,mem_univ,true_and,Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.subtype_apply]
    exact ⟨fun ⟨a,ha⟩ => ha ▸ (e a).property,fun h => ⟨e.symm ⟨v,h⟩,by simp⟩⟩⟩
  invFun f := Equiv.ofBijective (fun a => (⟨f.val a,
    (congrArg (fun X : Finset V => f.val a ∈ X) f.property).mp (mem_map.mpr ⟨a,mem_univ _,rfl⟩)⟩ : S)) (by
    constructor
    · intro a b h
      exact f.val.injective (congrArg Subtype.val h)
    · rintro ⟨v,hv⟩
      rw [←f.property] at hv
      obtain ⟨a,_,eq⟩ := mem_map.mp hv
      exact ⟨a,Subtype.ext eq⟩)
  left_inv e := Equiv.ext (fun _ => rfl)
  right_inv f := Subtype.ext (Function.Embedding.ext (fun _ => rfl))

theorem label_count {t : ℕ} {S : Finset V} (hS : S.card=t) :
    (univ.filter fun f : Fin t ↪ V => tupleLeaves f=S).card=t.factorial := by
  have e : Fin t ≃ S := Fintype.equivOfCardEq (by simp [hS])
  rw [←Fintype.card_subtype,←Fintype.card_congr (enumerateLeaves S), Fintype.card_equiv e, Fintype.card_fin]

theorem labelled_tuples_card (t : ℕ) (family : V → Finset (Finset V))
    (sizes : ∀ v S, S ∈ family v → S.card=t) :
    (labelledTuples t family).card=t.factorial * ∑ v, (family v).card := by
  have one (v : V) : (univ.filter (fun f : Fin t ↪ V => tupleLeaves f ∈ family v)).card =
      (family v).card*t.factorial := by
    rw [←sum_card_fiberwise_eq_card_filter univ (family v) tupleLeaves]
    exact sum_const_nat (fun S hS => label_count (sizes v S hS))
  rw [labelledTuples,Finset.card_filter,Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [←Finset.card_filter,one,mul_comm]

end
end GLS
