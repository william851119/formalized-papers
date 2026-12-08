import ColorfulKK.ColorConstant

namespace ColorfulKK.ColorSizes
open Finset
open scoped Classical
noncomputable section

abbrev Vertices (a b c : ℕ) := Fin a ⊕ (Fin b ⊕ Fin c)
private def tripleColor {a b c : ℕ} : Vertices a b c → Vertices a b c → Option (Fin 3)
  | .inl _,.inr (.inl _) | .inr (.inl _),.inl _ => some 0
  | .inl _,.inr (.inr _) | .inr (.inr _),.inl _ => some 1
  | .inr (.inl _),.inr (.inr _) | .inr (.inr _),.inr (.inl _) => some 2
  | _,_ => none

def tripartite (a b c : ℕ) : Graph (Vertices a b c) 3 where
  color := tripleColor
  loopless := by rintro (x|(y|z)) <;> rfl
  symm := by rintro (x|(y|z)) (x'|(y'|z')) <;> rfl

theorem tripartite_edges (a b c : ℕ) (i : Fin 3) :
    ((tripartite a b c).colorEdges i).card=![a*b,a*c,b*c] i := by
  let G := tripartite a b c
  have d := G.degree_color_count i
  simp only [Graph.neighbors,card_filter,Fintype.sum_sum_type] at d
  fin_cases i <;>
    simp [G,tripartite,tripleColor,Nat.mul_comm] at d ⊢ <;> omega

private def choice (a b c : ℕ) (t : Fin a×Fin b×Fin c) : Finset (Vertices a b c) :=
  {Sum.inl t.1,Sum.inr (Sum.inl t.2.1),Sum.inr (Sum.inr t.2.2)}

private theorem choice_ok (a b c : ℕ) (t : Fin a×Fin b×Fin c) :
    choice a b c t∈(tripartite a b c).cliques 3 := by
  rw [Graph.mem_cliques]
  refine ⟨by simp [choice],?_,?_⟩
  · intro x hx y hy d
    simp only [choice,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> first | exact (d rfl).elim | rfl
  · intro x hx y hy z hz p q r
    simp only [choice,mem_insert,mem_singleton] at hx hy hz
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
      first | exact (p rfl).elim | exact (q rfl).elim | exact (r rfl).elim | (simp only [tripartite,tripleColor]; decide)

theorem tripartite_triangles (a b c : ℕ) : a*b*c≤((tripartite a b c).cliques 3).card := by
  let f (t : Fin a×Fin b×Fin c) : ↥((tripartite a b c).cliques 3) := ⟨_,choice_ok a b c t⟩
  have inj : Function.Injective f := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ eq
    have setEq : choice a b c (x,y,z)=choice a b c (x',y',z') := congrArg Subtype.val eq
    have hx : Sum.inl x∈choice a b c (x',y',z') := setEq ▸ mem_insert_self ..
    have hy : Sum.inr (Sum.inl y)∈choice a b c (x',y',z') := by rw [←setEq]; simp [choice]
    have hz : Sum.inr (Sum.inr z)∈choice a b c (x',y',z') := by rw [←setEq]; simp [choice]
    simpa [choice] using And.intro hx (And.intro hy hz)
  simpa [Nat.mul_assoc] using Fintype.card_le_of_injective f inj

end
end ColorfulKK.ColorSizes
