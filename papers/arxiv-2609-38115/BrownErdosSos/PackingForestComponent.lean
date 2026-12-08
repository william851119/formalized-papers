import BrownErdosSos.PackingForestMerge
import Mathlib.Data.Finset.Max

namespace BrownErdosSos.Packing
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Finite W] {r t k : ℕ} {S : Seed V r t}

theorem local_forest {P : Family V W} {blue : Graph W}
    (fit : t≤r) (ht : 0<t) (strict : StrictFree S.E (r-t) t k) (sp : Spread t P)
    (adm : ∀f∈P,Admissible S blue f) {f : V↪W} (fp : f∈P) :
    ∃A⊆P,f∈A ∧ (view S k A).IsAcyclic ∧
      ∀C⊆P,Atom S k C→(A∩C).Nonempty→C⊆A := by
  let G := P.powerset.filter fun A=>f∈A ∧ TreeSize t A ∧ (view S k A).IsAcyclic
  have start : {f}∈G := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr fp),
    mem_singleton_self _,copy_tree (copy_dimension S fit) f,singleton_forest S k f⟩
  obtain ⟨A,mem,maximal⟩ := G.exists_max_image card ⟨_,start⟩
  obtain ⟨inside,fa,a,forest⟩ := mem_filter.mp mem
  have ap := mem_powerset.mp inside
  refine ⟨A,ap,fa,forest,?_⟩
  intro C cp atom meet
  have c := atom.tree (sp.sub cp) fit ht strict
  have proper := atom.proper (sp.sub cp) fit ht strict
  rcases conflict_inside sp ap cp a c proper with sub|small
  · exact sub
  obtain ⟨y,ym⟩ := meet
  have one := card_pos.mpr ⟨y,ym⟩
  obtain ⟨u,eq⟩ := card_eq_one.mp (by omega : (A∩C).card=1)
  have up := union_subset ap cp
  have sp' := sp.sub up
  have both := merge_forest fit ht strict (fun g hg=>adm g (up hg)) sp' a c eq forest (atom.forest (sp.sub cp) fit)
  have can : A∪C∈G := mem_filter.mpr ⟨mem_powerset.mpr up,mem_union_left _ fa,
    (tree_union sp' a c ⟨y,ym⟩).1,both⟩
  exact subset_union_right.trans (subset_of_eq (eq_of_subset_of_card_le subset_union_left (maximal _ can)).symm)

end
end BrownErdosSos.Packing
