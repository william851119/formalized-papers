import VertexMinor.OrderedPivot
import EvenDegeneracy.QueryRows
import EvenDegeneracy.Random.Events

namespace VertexMinor.Bipartite
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {A B I J : Type*}

def joinSides (f : A ↪ I) (g : B ↪ J) : A⊕B ↪ I⊕J :=
  ⟨Sum.map f g,by rintro (x|x) (y|y) h <;> simp_all [f.injective.eq_iff,g.injective.eq_iff]⟩

theorem Ordered.MinorOn.trans {X Y Z : Type*} {G : Ordered Z} {H : Ordered Y} {K : Ordered X}
    {u : Y ↪ Z} {v : X ↪ Y} (a : G.MinorOn u H) (b : H.MinorOn v K) : G.MinorOn (v.trans u) K := by
  obtain ⟨G',piv,rfl⟩ := a
  obtain ⟨H',piv',eq⟩ := b
  obtain ⟨G'',more,restricted⟩ := piv'.lift G' u
  exact ⟨G'',piv.trans more,by change (G''.restrict u).restrict v=K; rw [restricted,eq]⟩

theorem restrict_matrix (M : Matrix I J Bit) (f : A ↪ I) (g : B ↪ J) :
    (ofMatrix M).restrict (joinSides f g)=ofMatrix (M.submatrix f g) := by
  apply Ordered.ext
  · ext a b
    rcases a with a|a <;> rcases b with b|b <;> rfl
  · ext x
    rcases x with x|x <;> simp [Ordered.restrict,joinSides,ofMatrix]

variable [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]

/-- Selecting an arbitrary row and column injection preserves the product law. -/
theorem submatrix_law (f : A ↪ I) (g : B ↪ J) (p : ℝ) (hp : 0≤p) (hq : p≤1) :
    push (iidBits p hp hq (I×J)) (fun x a=>x (f a.1,g a.2))=iidBits p hp hq (A×B) := by
  let e : A×B ↪ I×J := ⟨fun i=>(f i.1,g i.2),fun x y eq=>Prod.ext
    (f.injective (congrArg Prod.fst eq)) (g.injective (congrArg Prod.snd eq))⟩
  exact iid_subvector p hp hq e

theorem submatrix_prob (f : A ↪ I) (g : B ↪ J) (p : ℝ) (hp : 0≤p) (hq : p≤1)
    (E : Matrix A B Bit→Prop) :
    prob (iidBits p hp hq (I×J)) (fun x=>E (Matrix.submatrix (Function.curry x) f g)) =
      prob (iidBits p hp hq (A×B)) (fun x=>E (Function.curry x)) := by
  rw [←submatrix_law f g p hp hq,prob_after_push]
  rfl

/-- Extend prescribed old rows (or columns) by fresh labels, preserving all original names. -/
theorem extend_embedding {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (f : X ↪ Z)
    (room : Fintype.card X+Fintype.card Y≤Fintype.card Z) :
    ∃ e : X⊕Y ↪ Z, ∀x,e (.inl x)=f x := by
  let T := univ.map f
  let W := {z:Z // z∉T}
  have count : Fintype.card X+Fintype.card W=Fintype.card Z := by
    have eq := Fintype.card_congr (Equiv.sumCompl (·∈T))
    simpa only [Fintype.card_sum,Fintype.card_coe,T,card_map,card_univ,W] using eq
  have fit : Fintype.card Y≤Fintype.card W := by omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le fit
  refine ⟨⟨Sum.elim f (fun y=>(g y).val),?_⟩,fun _=>rfl⟩
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (f.injective eq)
  · exact False.elim ((g y).prop (mem_map.mpr ⟨x,mem_univ _,eq⟩))
  · exact False.elim ((g x).prop (mem_map.mpr ⟨y,mem_univ _,eq.symm⟩))
  · exact congrArg Sum.inr (g.injective (Subtype.ext eq))

end
end VertexMinor.Bipartite
