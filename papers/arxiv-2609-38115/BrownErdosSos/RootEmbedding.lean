import BrownErdosSos.PackingCopies
import Mathlib.Data.Fintype.CardEmbedding

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

/-- The two restrictions of an injection taking the marked vertices into
the marked target and the remaining vertices into its complement. -/
abbrev SplitCode (p : Finset V) (x : Finset W) :=
  (p↪x) × ({a : V // a∉p} ↪ {b : W // b∉x})

def joinCode {p : Finset V} {x : Finset W} (c : SplitCode p x) : V↪W where
  toFun a := if h : a∈p then (c.1 ⟨a,h⟩).val else (c.2 ⟨a,h⟩).val
  inj' a b eq := by
    dsimp only at eq
    split_ifs at eq with ha hb hb
    · exact congrArg Subtype.val (c.1.injective (Subtype.ext eq))
    · exact ((c.2 ⟨b,hb⟩).prop (eq ▸ (c.1 ⟨a,ha⟩).prop)).elim
    · exact ((c.2 ⟨a,ha⟩).prop (eq.symm ▸ (c.1 ⟨b,hb⟩).prop)).elim
    · exact congrArg Subtype.val (c.2.injective (Subtype.ext eq))

omit [Fintype V] [Fintype W] in
theorem join_mem {p : Finset V} {x : Finset W} (c : SplitCode p x) (a : V) :
    joinCode c a∈x ↔ a∈p := by
  by_cases ha : a∈p
  · simp [joinCode,ha,(c.1 ⟨a,ha⟩).prop]
  · simp [joinCode,ha,(c.2 ⟨a,ha⟩).prop]

def splitEquiv (p : Finset V) (x : Finset W) :
    {f : V↪W // ∀a,f a∈x ↔ a∈p} ≃ SplitCode p x where
  toFun f := (⟨fun a=>⟨f.val a.val,(f.prop a).mpr a.prop⟩,fun _ _ eq=>Subtype.ext (f.val.injective (congrArg Subtype.val eq))⟩,
    ⟨fun a=>⟨f.val a.val,fun h=>a.prop ((f.prop a).mp h)⟩,fun _ _ eq=>Subtype.ext (f.val.injective (congrArg Subtype.val eq))⟩)
  invFun c := ⟨joinCode c,join_mem c⟩
  left_inv f := by
    apply Subtype.ext
    ext a
    by_cases h : a∈p <;> simp_all [joinCode]
  right_inv c := by
    apply Prod.ext
    · apply Function.Embedding.ext
      intro a
      apply Subtype.ext
      simp [joinCode]
    · apply Function.Embedding.ext
      intro a
      apply Subtype.ext
      simp [joinCode,a.prop]

omit [Fintype V] [Fintype W] in
theorem image_eq_iff_split (p : Finset V) (x : Finset W) (sizes : p.card=x.card) (f : V↪W) :
    p.map f=x ↔ ∀a,f a∈x ↔ a∈p := by
  constructor
  · rintro rfl a
    simp
  · intro h
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨a,mem,rfl⟩ := mem_map.mp hw
      exact (h a).mpr mem
    · simp [sizes]

def imageFiber (p : Finset V) (x : Finset W) := univ.filter (fun f : V↪W=>p.map f=x)

theorem mem_imageFiber (p : Finset V) (x : Finset W) (f : V↪W) :
    f∈imageFiber p x ↔ p.map f=x := by simp [imageFiber]

theorem image_count (p : Finset V) (x : Finset W) (sizes : p.card=x.card) :
    (imageFiber p x).card=
      x.card.factorial*(Fintype.card W-x.card).descFactorial (Fintype.card V-p.card) := by
  have eq := Fintype.card_congr (splitEquiv p x)
  have c1 : Fintype.card {a : V // a∉p} = Fintype.card V-p.card := by simp
  have c2 : Fintype.card {a : W // a∉x} = Fintype.card W-x.card := by simp
  simp only [SplitCode,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_coe,c1,c2] at eq
  unfold imageFiber
  simp_rw [image_eq_iff_split p x sizes]
  simpa only [Fintype.card_subtype,sizes,Nat.descFactorial_self] using eq

end
end BrownErdosSos.Packing
