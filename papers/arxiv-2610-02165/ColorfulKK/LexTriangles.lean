import ColorfulKK.PlaneTriangles

namespace ColorfulKK.Graph
open Finset CliquePowers
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}
variable (G : Graph V r) (H : Graph W r)

/-- Replace every vertex of G by a copy of H, using the color in G between
different copies. -/
def lexProduct : Graph (V×W) r where
  color x y := if x.1=y.1 then H.color x.2 y.2 else G.color x.1 y.1
  symm x y := by by_cases h : x.1=y.1 <;> simp [h,Ne.symm,G.symm x.1 y.1,H.symm x.2 y.2]
  loopless x := by simp [H.loopless]

private def colorful {α : Type*} (F : Graph α r) (x y z : α) :=
  (F.color x y).isSome=true ∧ (F.color x z).isSome=true ∧ (F.color y z).isSome=true ∧
  F.color x y≠F.color x z ∧ F.color x y≠F.color y z ∧ F.color x z≠F.color y z

private theorem colorful_iff {α : Type*} (F : Graph α r) (x y z : α) :
    colorful F x y z ↔ F.Rainbow x y z := by
  have ne {a b} (h : (F.color a b).isSome=true) : a≠b := by rintro rfl; simp [F.loopless] at h
  exact ⟨fun h=>⟨ne h.1,ne h.2.1,ne h.2.2.1,h⟩,fun h=>h.2.2.2⟩

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem lex_rainbow (x y z : V×W) :
    (G.lexProduct H).Rainbow x y z ↔ (G.Rainbow x.1 y.1 z.1) ∨
        (x.1=y.1 ∧ x.1=z.1 ∧ H.Rainbow x.2 y.2 z.2) := by
  rw [←colorful_iff,←colorful_iff,←colorful_iff]
  by_cases xy : x.1=y.1 <;> by_cases xz : x.1=z.1 <;> by_cases yz : y.1=z.1 <;>
    simp_all [colorful,lexProduct,G.loopless,G.symm z.1 y.1]

abbrev Tri {α : Type*} (F : Graph α r) := {z : α×α×α // F.Rainbow z.1 z.2.1 z.2.2}

private def splitTriangle : Tri (G.lexProduct H) ≃ (Tri G × (W×W×W)) ⊕ (V×Tri H) where
  toFun z := if h : G.Rainbow z.val.1.1 z.val.2.1.1 z.val.2.2.1 then
    .inl (⟨(z.val.1.1,z.val.2.1.1,z.val.2.2.1),h⟩,(z.val.1.2,z.val.2.1.2,z.val.2.2.2))
    else .inr (z.val.1.1,⟨(z.val.1.2,z.val.2.1.2,z.val.2.2.2),(((G.lex_rainbow H ..).mp z.prop).resolve_left h).2.2⟩)
  invFun
    | .inl (z,(u,v,w)) => ⟨((z.val.1,u),(z.val.2.1,v),(z.val.2.2,w)),(G.lex_rainbow H ..).mpr (Or.inl z.prop)⟩
    | .inr (x,z) => ⟨((x,z.val.1),(x,z.val.2.1),(x,z.val.2.2)),(G.lex_rainbow H ..).mpr (Or.inr ⟨rfl,rfl,z.prop⟩)⟩
  left_inv := by
    rintro ⟨⟨⟨x,u⟩,⟨y,v⟩,⟨z,w⟩⟩,h⟩
    by_cases outer : G.Rainbow x y z
    · simp [outer]
    · obtain ⟨rfl,rfl,_⟩ : x=y ∧ x=z ∧ H.Rainbow u v w := ((G.lex_rainbow H ..).mp h).resolve_left outer
      simp [outer]
  right_inv := by
    rintro (⟨⟨⟨x,y,z⟩,h⟩,⟨u,v,w⟩⟩|⟨x,⟨⟨u,v,w⟩,h⟩⟩)
    · simp [h]
    · have off : ¬G.Rainbow x x x := fun q=>q.1 rfl
      simp [off]

private theorem count_tri {α : Type*} [Fintype α] [DecidableEq α] (F : Graph α r) :
    Fintype.card (Tri F)=6*(F.cliques 3).card :=
    (Fintype.card_congr F.rainbowEquiv).symm.trans (Ordered.card (F.cliques_uniform 3))

theorem lex_count : ((G.lexProduct H).cliques 3).card =
    (G.cliques 3).card*(Fintype.card W)^3+Fintype.card V*(H.cliques 3).card := by
  have eq := Fintype.card_congr (G.splitTriangle H)
  simp only [Fintype.card_sum,Fintype.card_prod,count_tri] at eq
  nlinarith only [eq]

end
end ColorfulKK.Graph
