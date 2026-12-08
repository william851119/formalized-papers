import EdgeInducibility.LocalOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {V X W : Type*}

/-- Replace the vertices of G by fibers of part. Within each fiber, H is inserted
with the indicated choice of opposite signs; across fibers the old signs are retained. -/
def substitute (G : LocalGraph V) (H : LocalGraph X) (part : X→V)
    (signs : X→Bool ≃ Bool) : LocalGraph X where
  mult x y := if part x.1=part y.1 then H.mult (x.1,signs x.1 x.2) (y.1,signs y.1 y.2)
    else G.mult (part x.1,x.2) (part y.1,y.2)
  symm x y := by
    by_cases h : part x.1=part y.1 <;> simp [h,eq_comm (a:=part y.1) (b:=part x.1),H.symm,G.symm]
  loopless v i j := by simp [H.loopless]

/-- Pull a local graph back by an arbitrary vertex map, producing independent
fibers with replicated external incidences. -/
def clone (G : LocalGraph V) (f : X→V) : LocalGraph X where
  mult x y := G.mult (f x.1,x.2) (f y.1,y.2)
  symm _ _ := G.symm _ _
  loopless _ _ _ := G.loopless _ _ _

/-- A switch sending a specified forward sign to its desired value. -/
def align (a b : Bool) : Bool ≃ Bool := if a=b then Equiv.refl _ else Equiv.swap a b

@[simp] theorem align_apply (a b : Bool) : align a b a=b := by
  by_cases h : a=b <;> simp [align,h]

private theorem small_rank [Fintype X] (j : X ↪ ℕ) (x : X) : j x<1+∑y,j y := by
  have le := single_le_sum (f:=fun y=>j y) (fun _ _=>Nat.zero_le _) (mem_univ x)
  omega

/-- The compatible replacement in Lemma 4.10 has the concatenation of the
outer and inner topological orders as a topological order. -/
def substituteOrder [Fintype X] {G : LocalGraph V} {H : LocalGraph X}
    (outer : G.TopologicalOrder) (inner : H.TopologicalOrder) (part : X→V)
    (signs : X→Bool ≃ Bool) (agree : ∀x, signs x (outer.forward (part x))=inner.forward x) :
    (substitute G H part signs).TopologicalOrder := by
  let width := 1+∑x,inner.rank x
  let rank : X ↪ ℕ := {
    toFun := fun x=>width*outer.rank (part x)+inner.rank x
    inj' := by
      intro x y h
      apply inner.rank.injective
      have hx : inner.rank x<width := small_rank inner.rank x
      have hy : inner.rank y<width := small_rank inner.rank y
      have eq := congrArg (· %width) h
      simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt hy] using eq }
  refine ⟨rank,fun x=>outer.forward (part x),?_⟩
  intro x y i j lt e
  change width*outer.rank (part x)+inner.rank x<width*outer.rank (part y)+inner.rank y at lt
  by_cases eq : part x=part y
  · rw [eq] at lt
    have h := inner.signs x y _ _ (Nat.lt_of_add_lt_add_left lt)
      (by simpa only [substitute,if_pos eq] using e)
    exact (signs x).injective (h.trans (agree x).symm)
  · have ordered : outer.rank (part x)<outer.rank (part y) := by
      by_contra! back
      have strict := lt_of_le_of_ne back (fun h=>eq (outer.rank.injective h.symm))
      have big := Nat.mul_le_mul_left width strict
      rw [Nat.mul_succ] at big
      have bound : inner.rank y<width := small_rank inner.rank y
      omega
    exact outer.signs _ _ _ _ ordered (by simpa only [substitute,if_neg eq] using e)

/-- The existential, sign-compatible form used by the iterated blowups. -/
theorem lemma4_10 [Fintype V] [Fintype X] (G : LocalGraph V) (H : LocalGraph X)
    (outer : G.Acyclic) (inner : H.Acyclic) (part : X→V) :
    ∃ signs : X→Bool ≃ Bool, (substitute G H part signs).Acyclic := by
  obtain ⟨o⟩ := proposition4_8 outer
  obtain ⟨i⟩ := proposition4_8 inner
  exact ⟨fun x=>align (o.forward (part x)) (i.forward x),
    (substituteOrder o i part _ (fun _=>align_apply _ _)).acyclic⟩

/-- Uniform substitution over the outer vertices. -/
def lexProduct (G : LocalGraph V) (H : LocalGraph W) (signs : V×W→Bool ≃ Bool) :
    LocalGraph (V×W) := substitute G (clone H Prod.snd) Prod.fst signs

theorem acyclic_clone {G : LocalGraph V} (acyclic : G.Acyclic) (f : X→V) :
    (clone G f).Acyclic := by
  rintro ⟨k,v,o,a,edges,alt⟩
  exact acyclic ⟨k,f ∘ v,o,a,edges,alt⟩

theorem acyclic_lexProduct [Fintype V] [Fintype W] (G : LocalGraph V) (H : LocalGraph W)
    (outer : G.Acyclic) (inner : H.Acyclic) : ∃ signs, (lexProduct G H signs).Acyclic :=
  lemma4_10 G (clone H Prod.snd) outer (acyclic_clone inner _) _

end
end EdgeInducibility.LocalGraph
