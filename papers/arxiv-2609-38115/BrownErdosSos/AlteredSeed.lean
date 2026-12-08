import BrownErdosSos.AlterationSample
import BrownErdosSos.Tree

namespace BrownErdosSos.Alteration
open Finset Packing
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N r t : ℕ}

/-- The new ground set retains just the vertices of the surviving copies. -/
def ground (M : Finset (Transversal V N)) : Finset (V×Fin N) := M.biUnion fun f=>univ.map (embed f)

def intoGround (M : Finset (Transversal V N)) (f : M) : V↪ground M where
  toFun v := ⟨embed f.val v,mem_biUnion.mpr ⟨f.val,f.prop,mem_map.mpr ⟨v,mem_univ _,rfl⟩⟩⟩
  inj' _ _ eq := (embed f.val).injective (congrArg Subtype.val eq)

def copies (M : Finset (Transversal V N)) (A : Graph V) : Graph (ground M) :=
  univ.biUnion fun f : M=>relabel (intoGround M f) A

theorem copies_mem (M : Finset (Transversal V N)) (A : Graph V) (e : Finset (ground M)) :
    e∈copies M A ↔ ∃ f : M,e∈relabel (intoGround M f) A := by simp [copies]

theorem copies_uniform (M : Finset (Transversal V N)) {A : Graph V} {u : ℕ} (un : Uniform A u) :
    Uniform (copies M A) u := by
  intro e he
  obtain ⟨f,hf⟩ := (copies_mem ..).mp he
  exact uniform_relabel _ un e hf

theorem copies_nonempty (M : Finset (Transversal V N)) (live : M.Nonempty) {A : Graph V}
    (nz : A.Nonempty) : (copies M A).Nonempty := by
  obtain ⟨f,hf⟩ := live
  obtain ⟨e,he⟩ := nz
  exact ⟨e.map (intoGround M ⟨f,hf⟩),(copies_mem ..).mpr ⟨⟨f,hf⟩,mem_map.mpr ⟨e,he,rfl⟩⟩⟩

theorem copies_span (S : Seed V r t) (M : Finset (Transversal V N)) : vertices (copies M S.E)=univ := by
  apply eq_univ_iff_forall.mpr
  intro v
  obtain ⟨f,hf,hv⟩ := mem_biUnion.mp v.prop
  obtain ⟨z,_,eq⟩ := mem_map.mp hv
  have used : z∈vertices S.E := S.spanning ▸ mem_univ _
  obtain ⟨e,he,hz⟩ := mem_vertices.mp used
  let g := intoGround M ⟨f,hf⟩
  refine mem_vertices.mpr ⟨e.map g,(copies_mem ..).mpr ⟨⟨f,hf⟩,mem_map.mpr ⟨e,he,rfl⟩⟩,
    mem_map.mpr ⟨z,hz,Subtype.ext eq⟩⟩

/-- The seed after alteration reserves the images of the old reserved
sets and of the dangerous t-sets. -/
def alteredSeed (S : Seed V r t) (b : ℕ) (M : Finset (Transversal V N)) (live : M.Nonempty) :
    Seed (ground M) r t where
  E := copies M S.E
  J := copies M S.J∪copies M (dangerous S b)
  nonemptyE := copies_nonempty M live S.nonemptyE
  spanning := copies_span S M
  uniformE := copies_uniform M S.uniformE
  uniformJ := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact copies_uniform M S.uniformJ z h
    · exact copies_uniform M (fun p hp=>(mem_dangerous S b p).mp hp |>.1) z h
  reserved := by
    intro z hz
    obtain ⟨e,he,ze,size⟩ := mem_shadow.mp hz
    obtain ⟨f,hf⟩ := (copies_mem ..).mp he
    exact mem_union_left _ ((copies_mem ..).mpr ⟨f,shadow_reserved S _ (mem_shadow.mpr ⟨e,hf,ze,size⟩)⟩)

theorem copies_card_le (M : Finset (Transversal V N)) (A : Graph V) :
    (copies M A).card≤M.card*A.card := by
  have raw := card_biUnion_le (s:=(univ : Finset M)) (t:=fun f=>relabel (intoGround M f) A)
  simpa [copies] using raw

end
end BrownErdosSos.Alteration
