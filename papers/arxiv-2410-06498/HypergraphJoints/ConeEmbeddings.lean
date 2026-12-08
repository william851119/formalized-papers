import HypergraphJoints.ConeExtension
import Mathlib.Data.Fintype.Perm

namespace HypergraphJoints.Cone
open Finset Function
open scoped Classical
noncomputable section
variable {d : ℕ} {V : Type} [Fintype V]

/-- Count embeddings of a labeled copy in addition to the vertex supports
of Definition 1.3. This permits either convention in Theorem 1.2. -/
def embeddings (H : Finset (Finset (Fin d))) (G : Finset (Finset V)) :=
  (univ : Finset (Fin d↪V)).filter (fun f=>∀e∈H,e.map f∈G)

theorem embedding_counts (H : Finset (Finset (Fin d))) (G : Finset (Finset V)) :
    (supports H 0 G).card≤(embeddings H G).card ∧
    (embeddings H G).card≤(supports H 0 G).card*d.factorial := by
  let B := embeddings H G
  let S := supports H 0 G
  let vertex (f : Fin d↪V) := univ.map f
  have image : B.image vertex=S := by
    ext D
    simp only [S,mem_image,mem_supports,zero_contains]
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨f,rfl,(mem_filter.mp hf).2⟩
    · rintro ⟨f,eq,good⟩
      exact ⟨f,mem_filter.mpr ⟨mem_univ _,good⟩,eq⟩
  change S.card≤B.card ∧ B.card≤S.card*d.factorial
  refine ⟨by rw [←image]; exact card_image_le,?_⟩
  let carrier (f : B) : S := ⟨vertex f.val,image ▸ mem_image_of_mem _ f.property⟩
  let order (f : B) : Fin d ≃ ↥(carrier f).val := Equiv.ofBijective
    (fun i=>⟨f.val i,mem_map_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ eq=> f.val.injective (congrArg Subtype.val eq),fun v=>by
      obtain ⟨i,_,eq⟩:=mem_map.mp v.property
      exact ⟨i,Subtype.ext eq⟩⟩
  let T := (D : S) × (Fin d ≃ ↥D.val)
  let encode (f : B) : T := ⟨carrier f,order f⟩
  let readAt (v : T) (i : Fin d) := (v.2 i).val
  have inj : Injective encode := by
    intro f g eq
    apply Subtype.ext
    exact Embedding.ext (fun i=>congrArg (fun v=>readAt v i) eq)
  have choices (D : S) : Fintype.card (Fin d ≃ ↥D.val)=d.factorial := by
    have size : Fintype.card ↥D.val=d := by
      rw [Fintype.card_coe]
      simpa using support_card D.property
    simpa using Fintype.card_equiv (Fintype.equivFinOfCardEq size).symm
  have bound := Fintype.card_le_of_injective encode inj
  simpa [T,Fintype.card_sigma,choices] using bound

end
end HypergraphJoints.Cone
