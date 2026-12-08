import BrownErdosSos.AlteredSeed

namespace BrownErdosSos.Alteration
open Finset Packing
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N r t : ℕ}

def inclusion (M : Finset (Transversal V N)) : ground M ↪ V×Fin N := Function.Embedding.subtype _

theorem lift_image (M : Finset (Transversal V N)) (f : M) (e : Finset V) :
    (e.map (intoGround M f)).map (inclusion M)=e.map (embed f.val) := by rw [map_map]; rfl

def markSet {B : Graph V} (z : Mark B N) : Finset (V×Fin N) :=
  z.1.val.attach.image fun v=>(v.val,z.2 v)

omit [Fintype V] in
theorem mark_restriction {B : Graph V} (p : B) (f : Transversal V N) :
    markSet (⟨p,restriction p.val f⟩ : Mark B N)=p.val.map (embed f) := by
  ext w
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact mem_map.mpr ⟨v.val,v.prop,rfl⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    exact mem_image.mpr ⟨⟨v,hv⟩,mem_attach ..,rfl⟩

theorem dangerous_card_le (B : Graph V) (ω : Finset (Atom B N)) (M : Finset (Transversal V N))
    (selectedM : M⊆selected B ω) : (copies M B).card≤ω.toRight.card := by
  let up := (mapEmbedding (inclusion M)).toEmbedding
  have sub : (copies M B).map up⊆ω.toRight.image markSet := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
    obtain ⟨f,hf⟩ := (copies_mem ..).mp hz
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hf
    have present := (mem_filter.mp (selectedM f.prop)).2.2 ⟨p,hp⟩
    exact mem_image.mpr ⟨⟨⟨p,hp⟩,restriction p f.val⟩,by simpa using present,
      (mark_restriction ⟨p,hp⟩ f.val).trans (lift_image M f p).symm⟩
  simpa only [card_map] using (card_le_card sub).trans card_image_le

theorem distinct_copies (S : Seed V r t) (tr : t<r) (M : Finset (Transversal V N))
    (collision : ∀f g : M,f≠g→((univ.map (embed f.val))∩(univ.map (embed g.val))).card≤t)
    {f g : M} (ne : f≠g) : Disjoint (relabel (intoGround M f) S.E) (relabel (intoGround M g) S.E) := by
  refine disjoint_left.mpr fun {z} zf zg=>?_
  have size := uniform_relabel _ S.uniformE z zf
  have inside (i : M) (mem : z∈relabel (intoGround M i) S.E) :
      z.map (inclusion M)⊆univ.map (embed i.val) := by
    obtain ⟨p,_,rfl⟩ := mem_map.mp mem
    rw [show (mapEmbedding (intoGround M i)).toEmbedding p=p.map (intoGround M i) from rfl,lift_image]
    exact map_subset_map.mpr (subset_univ p)
  have h := (card_le_card (subset_inter (inside f zf) (inside g zg))).trans (collision f g ne)
  rw [card_map,size] at h
  omega

theorem seed_sizes (S : Seed V r t) (tr : t<r) (b : ℕ) (M : Finset (Transversal V N))
    (live : M.Nonempty) (ω : Finset (Atom (dangerous S b) N)) (selectedM : M⊆selected _ ω)
    (apart : ∀f g : M,f≠g→((univ.map (embed f.val))∩(univ.map (embed g.val))).card≤t) :
    (alteredSeed S b M live).E.card=M.card*S.E.card ∧
      (alteredSeed S b M live).J.card≤M.card*S.J.card+ω.toRight.card := by
  constructor
  · change (univ.biUnion (fun f : M=>relabel (intoGround M f) S.E)).card=_
    rw [card_biUnion (fun f _ g _ ne=>distinct_copies S tr M apart ne)]
    simp
  · exact (card_union_le ..).trans (Nat.add_le_add (copies_card_le M S.J) (dangerous_card_le _ ω M selectedM))

end
end BrownErdosSos.Alteration
