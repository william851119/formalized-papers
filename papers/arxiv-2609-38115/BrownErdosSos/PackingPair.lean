import BrownErdosSos.PackingExtensions

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] {r t k : ℕ} {S : Seed V r t}

omit [Fintype V] in
theorem vertices_union (A B : Graph V) : vertices (A∪B)=vertices A∪vertices B := by
  ext; simp [vertices]
  grind

theorem pair_overlap (fit : t≤r) (ht : 0<t) (strict : StrictFree S.E (r-t) t k) (girth : GirthAbove S (k/2))
    {M : Finset (V ↪ W)} (bad : minimalConflict S k M) (two : M.card=2) (blue : Graph W)
    (ok : ∀f∈M,Admissible S blue f) : LargePair t M := by
  rcases bad.1 with ⟨match',A,sub,low,high,tight,mixed⟩|big
  · have alive := all_contribute bad match' sub low high tight mixed
    obtain ⟨f,g,ne,rfl⟩ := card_eq_two.mp two
    have fM : f∈({f,g} : Finset (V ↪ W)) := by simp
    have gM : g∈({f,g} : Finset (V ↪ W)) := by simp
    let U := portion A S f
    let T := portion A S g
    have all : U∪T=A := by
      simpa [U,T,slice] using slice_all sub
    have dis : Disjoint U T := (edge_disjoint S fit f g (match' fM gM ne)).mono inter_subset_right inter_subset_right
    have size : U.card+T.card=A.card := (card_union_of_disjoint dis).symm.trans (congrArg card all)
    have total : (vertices U∪vertices T).card≤(r-t)*(U.card+T.card)+t := by rw [←vertices_union,all,size]; exact tight.2
    exact ⟨f,fM,g,gM,ne,two_copy_overlap fit ht strict girth (ok f fM) (ok g gM) (match' fM gM ne)
      inter_subset_right inter_subset_right (alive f fM) (alive g gM) (size ▸ high) total⟩
  · exact big

theorem pair_extension_bound (fit : t≤r) (ht : 0<t) (strict : StrictFree S.E (r-t) t k)
    (girth : GirthAbove S (k/2)) {M : Finset (V ↪ W)} (bad : minimalConflict S k M) (two : M.card=2)
    (blue : Graph W) (ok : ∀f∈M,Admissible S blue f) (f : V ↪ W) (hf : f∈M) :
    (labels M\supportOf f).card+t+1≤Fintype.card V := by
  obtain ⟨a,ha,b,hb,ne,large⟩ := pair_overlap fit ht strict girth bad two blue ok
  have same : {a,b}=M := eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [two,ne])
  rw [←same] at hf ⊢
  rcases mem_insert.mp hf with rfl|h
  · have eq : labels {f,b}\supportOf f=supportOf b\supportOf f := by ext; simp [labels]; grind
    rw [eq]
    have inter := card_sdiff_add_card_inter (supportOf b) (supportOf f)
    rw [inter_comm] at inter
    simp only [supportOf,card_map,card_univ] at inter
    change t<(univ.map f∩univ.map b).card at large
    change (univ.map b\univ.map f).card+t+1≤_
    omega
  · obtain rfl := mem_singleton.mp h
    have eq : labels {a,f}\supportOf f=supportOf a\supportOf f := by ext; simp [labels]; grind
    rw [eq]
    have inter := card_sdiff_add_card_inter (supportOf a) (supportOf f)
    simp only [supportOf,card_map,card_univ] at inter
    change t<(univ.map a∩univ.map f).card at large
    change (univ.map a\univ.map f).card+t+1≤_
    omega

end
end BrownErdosSos.Packing
