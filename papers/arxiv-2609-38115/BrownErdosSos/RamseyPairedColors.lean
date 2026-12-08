import BrownErdosSos.RamseySplits

namespace BrownErdosSos.Ramsey.Splits
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {r : ℕ} {H : Graph V} (Q : Splits H r)

def relabel (x : Finset V) : Finset V :=
  if h : ∃ e : ↥H,(Q.split e).part true=x then (Q.split h.choose).part false else x

theorem left_ne_right (e f : ↥H) : (Q.split e).part false≠(Q.split f).part true := by
  intro h
  exact Bool.false_ne_true (Q.unique _ _ _ _ h).2

theorem relabel_left (e : ↥H) : Q.relabel ((Q.split e).part false)=(Q.split e).part false := by
  apply dif_neg
  rintro ⟨f,hf⟩
  exact Q.left_ne_right e f hf.symm

theorem relabel_right (e : ↥H) : Q.relabel ((Q.split e).part true)=(Q.split e).part false := by
  have h : ∃ f : ↥H,(Q.split f).part true=(Q.split e).part true := ⟨e,rfl⟩
  rw [relabel,dif_pos h,(Q.unique _ _ _ _ h.choose_spec).1]

theorem collision {x y : Finset V} (ne : x≠y) (eq : Q.relabel x=Q.relabel y) :
    ∃e : ↥H,(x=(Q.split e).part true ∧ y=(Q.split e).part false) ∨
        (y=(Q.split e).part true ∧ x=(Q.split e).part false) := by
  unfold relabel at eq
  split at eq
  next hx =>
    split at eq
    next hy =>
      have ij := (Q.unique _ _ _ _ eq).1
      exact (ne (hx.choose_spec.symm.trans (ij ▸ hy.choose_spec))).elim
    next => exact ⟨_,Or.inl ⟨hx.choose_spec.symm,eq.symm⟩⟩
  next =>
    split at eq
    next hy => exact ⟨_,Or.inr ⟨hy.choose_spec.symm,eq⟩⟩
    next => exact (ne eq).elim

def full (T : Graph V) : Finset ↥H :=
  univ.filter fun e=>(Q.split e).part false∈T ∧ (Q.split e).part true∈T

/-- A color is repeated once precisely when both halves of its edge are present. -/
theorem palette (T : Graph V) : (T.image Q.relabel).card+(Q.full T).card=T.card := by
  classical
  let B := (Q.full T).image fun e=>(Q.split e).part true
  have sub : B⊆T := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp he).2.2
  have bc : B.card=(Q.full T).card := card_image_of_injective _ fun _ _ eq=>(Q.unique _ _ _ _ eq).1
  have left (e : ↥H) : (Q.split e).part false∉B := by
    intro h
    obtain ⟨f,_,eq⟩ := mem_image.mp h
    exact Q.left_ne_right _ _ eq.symm
  have complete (e : ↥H) (a : (Q.split e).part false∈T) (b : (Q.split e).part true∈T) :
      (Q.split e).part true∈B := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,a,b⟩)
  have pal : (T\B).image Q.relabel=T.image Q.relabel := by
    apply Subset.antisymm (image_subset_image sdiff_subset)
    intro c hc
    obtain ⟨x,xt,rfl⟩ := mem_image.mp hc
    by_cases h : x∈B
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(Q.split e).part false,mem_sdiff.mpr ⟨(mem_filter.mp he).2.1,left e⟩,
        (Q.relabel_left e).trans (Q.relabel_right e).symm⟩
    · exact mem_image_of_mem _ (mem_sdiff.mpr ⟨xt,h⟩)
  have inj : Set.InjOn Q.relabel ↑(T\B) := by
    intro x hx y hy eq
    by_contra ne
    obtain ⟨e,h|h⟩ := Q.collision ne eq
    · obtain ⟨rfl,rfl⟩ := h
      exact (mem_sdiff.mp hx).2 (complete e (mem_sdiff.mp hy).1 (mem_sdiff.mp hx).1)
    · obtain ⟨rfl,rfl⟩ := h
      exact (mem_sdiff.mp hy).2 (complete e (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)
  rw [←pal,card_image_of_injOn inj,←bc]
  exact card_sdiff_add_card_eq_card sub

theorem full_card (W : Finset V) : (Q.full (W.powersetCard r)).card=(H.filter (·⊆W)).card := by
  classical
  have eq : (Q.full (W.powersetCard r)).image Subtype.val=H.filter (·⊆W) := by
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      obtain ⟨a,b⟩ := (mem_filter.mp hf).2
      exact mem_filter.mpr ⟨f.property,(Q.split f).cover ▸ union_subset
        (mem_powersetCard.mp a).1 (mem_powersetCard.mp b).1⟩
    · intro he
      obtain ⟨eh,inc⟩ := mem_filter.mp he
      let f : ↥H := ⟨e,eh⟩
      have mem (i) : (Q.split f).part i∈W.powersetCard r :=
        mem_powersetCard.mpr ⟨((Q.split f).subset i).trans inc,(Q.split f).size i⟩
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,mem false,mem true⟩,rfl⟩
  rw [←eq,card_image_of_injective _ Subtype.val_injective]

end
end BrownErdosSos.Ramsey.Splits
