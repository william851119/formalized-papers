import KKEntropy.Questions
import KKEntropy.Sample
import KKEntropy.Shearer
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm

namespace KKEntropy.Questions
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {a b : ℕ} {A : Finset (Finset V)}

/-- Choose the distinguished b deletion coordinates of each set. -/
structure Marking (A : Finset (Finset V)) (a b : ℕ) where
  mark : A → Finset V
  sub : ∀ D, mark D ⊆ D.val
  marked : ∀ D, (mark D).card=b
  other : ∀ D, (D.val \ mark D).card=a

namespace Marking
variable (M : Marking A a b)

abbrev Label := (D : A) × ((Fin a ≃ ↥(D.val \ M.mark D)) × (Fin b ≃ ↥(M.mark D)))

def word (z : M.Label) : Fin (a+b) → V :=
  Fin.append (fun i => (z.2.1 i).val) (fun i => (z.2.2 i).val)

theorem right_set (z : M.Label) : univ.image (fun i : Fin b => M.word z (Fin.natAdd a i))=M.mark z.1 := by
  ext x
  simp only [word,Fin.append_right,mem_image,mem_univ,true_and]
  exact ⟨fun ⟨i,eq⟩ => eq ▸ (z.2.2 i).property,fun hx =>
    ⟨z.2.2.symm ⟨x,hx⟩,by simp⟩⟩

theorem word_set (z : M.Label) : univ.image (M.word z)=z.1.val := by
  ext x
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [word] using (mem_sdiff.mp (z.2.1 i).property).1
    · simpa [word] using M.sub z.1 (z.2.2 i).property
  · intro hx
    by_cases h : x∈M.mark z.1
    · exact ⟨Fin.natAdd a (z.2.2.symm ⟨x,h⟩),by simp [word]⟩
    · exact ⟨Fin.castAdd b (z.2.1.symm ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩),by simp [word]⟩

theorem injective_word (z : M.Label) : Function.Injective (M.word z) := by
  apply Fin.append_injective_iff.mpr
  refine ⟨(Subtype.val_injective.comp z.2.1.injective),Subtype.val_injective.comp z.2.2.injective,?_⟩
  intro i j e
  exact (mem_sdiff.mp (z.2.1 i).property).2 (e ▸ (z.2.2 j).property)

theorem label_injective : Function.Injective M.word := by
  rintro ⟨D,⟨l,r⟩⟩ ⟨D',⟨l',r'⟩⟩ e
  have eq : D.val=D'.val := (M.word_set _).symm.trans ((congrArg (fun w => univ.image w) e).trans (M.word_set _))
  obtain rfl : D=D' := Subtype.ext eq
  have left : l=l' := Equiv.ext fun i => Subtype.ext (by simpa [word] using congrFun e (Fin.castAdd b i))
  have right : r=r' := Equiv.ext fun i => Subtype.ext (by simpa [word] using congrFun e (Fin.natAdd a i))
  subst l'; subst r'; rfl

theorem card_label : Fintype.card M.Label=A.card*(a.factorial*b.factorial) := by
  classical
  have cnt {k : ℕ} (T : Finset V) (sz : T.card=k) : Fintype.card (Fin k ≃ ↥T)=k.factorial := by
    let e := Fintype.equivFinOfCardEq (show Fintype.card ↥T=k by simpa)
    exact (Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) e)).trans (by rw [Fintype.card_perm,Fintype.card_fin])
  rw [Fintype.card_sigma]
  simp [Fintype.card_prod,cnt _ (M.other _),cnt _ (M.marked _)]

end Marking

/-- A coordinate restriction supported on orderings of an h-edge has entropy
at most the logarithm of h! times the number of allowed edges. -/
theorem restricted_edge_bound {Ω : Type*} [Fintype Ω] [Fintype V] {r h : ℕ}
    (P : Law Ω) (X : Ω → Fin r → V) (inj : ∀ z,Function.Injective (X z))
    (S : Finset (Fin r)) (size : S.card=h) (H : Finset (Finset V))
    (un : ∀ E∈H,E.card=h) (edge : ∀ z,S.image (X z)∈H) :
    restrictedH P X S ≤ log ((H.card*h.factorial:ℕ):ℝ) := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥S=h by simpa)
  let encode (y : S→V) : Fin h→V := fun i => y (e.symm i)
  have enc : Function.Injective encode := fun _ _ eq => funext fun j => by simpa [encode] using congrFun eq (e j)
  let R := push P (fun z (i : S) => X z i)
  apply (support_bound R).1.trans
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty _)))
  rw [←Distinct.count_orderings (d:=h) le_rfl H un]
  exact_mod_cast card_le_card_of_injOn encode (fun y hy => by
    obtain ⟨z,rfl,_⟩ := (push_mass_pos_iff ..).mp ((mem_support ..).mp hy)
    apply mem_biUnion.mpr
    refine ⟨_,edge z,(Distinct.system V h).mem_tuples.mpr ⟨fun i => ?_,?_⟩⟩
    · exact mem_image.mpr ⟨(e.symm i).val,(e.symm i).property,rfl⟩
    · apply List.nodup_ofFn.mpr
      exact (inj z).comp (Subtype.val_injective.comp e.symm.injective)) enc.injOn

end
end KKEntropy.Questions
