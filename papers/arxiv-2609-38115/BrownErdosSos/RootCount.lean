import BrownErdosSos.RootedTuples
import BrownErdosSos.RootEmbedding

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r t n : ℕ}

/-- Count rooted labelled copies by the unique reserved set that maps to the root. -/
theorem roots_card (S : Seed V r t) (x : Finset (Fin n)) (size : x.card=t) :
    (roots S x).card=S.J.card*(t.factorial*(n-t).descFactorial (Fintype.card V-t)) := by
  classical
  let fiber (p : Finset V) := imageFiber p x
  have decomp : roots S x=S.J.biUnion fiber := by
    ext f
    simp [roots,relabel,fiber,mem_imageFiber]
    rfl
  have disj : (S.J : Set (Finset V)).PairwiseDisjoint fiber := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro f left right
    exact ne (map_injective f (((mem_imageFiber ..).mp left).trans ((mem_imageFiber ..).mp right).symm))
  rw [decomp,card_biUnion disj]
  have each (p : Finset V) (hp : p∈S.J) :
      (fiber p).card=t.factorial*(n-t).descFactorial (Fintype.card V-t) := by
    simpa only [fiber,size,S.uniformJ p hp,Fintype.card_fin] using
      image_count p x ((S.uniformJ p hp).trans size.symm)
  simp [sum_congr rfl each]

end
end BrownErdosSos.Packing
