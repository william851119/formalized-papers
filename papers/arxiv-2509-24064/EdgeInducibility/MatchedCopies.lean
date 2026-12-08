import EdgeInducibility.LocalDensity
import EdgeInducibility.LocalMatching
import EdgeInducibility.Counts

namespace EdgeInducibility.LocalGraph
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*}

def Iso.onPairs {L : LocalGraph V} {H : LocalGraph W} (e : Iso L H) : (V×Bool) ≃ (W×Bool) where
  toFun x := (e.vertex x.1,e.signs x.1 x.2)
  invFun y := (e.vertex.symm y.1,(e.signs (e.vertex.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

def Iso.onMatched {L : LocalGraph V} {H : LocalGraph W} (e : Iso L H) : L.matched ≃g H.matched where
  toEquiv := e.onPairs
  map_rel_iff' := by
    rintro ⟨u,i⟩ ⟨v,j⟩
    change (e.vertex u=e.vertex v ∧ e.signs u i≠e.signs v j ∨
      0<H.mult (e.vertex u,e.signs u i) (e.vertex v,e.signs v j)) ↔ (u=v ∧ i≠j ∨ 0<L.mult (u,i) (v,j))
    rw [←e.preserves]
    by_cases eq : u=v
    · subst v
      simp
    · simp [eq]

def pairSet (S : Finset W) : Finset (W×Bool) := S ×ˢ univ

theorem pairSet_injective : Function.Injective (pairSet (W:=W)) := by
  intro S T eq
  ext w
  have iff := Finset.ext_iff.mp eq (w,false)
  simpa [pairSet] using iff

def restrictMatched (H : LocalGraph W) (S : Finset W) :
    (H.restrict S).matched ≃g H.matched.induce (pairSet S : Set (W×Bool)) where
  toEquiv := {
    toFun := fun x=>⟨(x.1.val,x.2),mem_product.mpr ⟨x.1.prop,mem_univ _⟩⟩
    invFun := fun x=>(⟨x.val.1,(mem_product.mp x.prop).1⟩,x.val.2)
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  map_rel_iff' := by
    rintro ⟨u,i⟩ ⟨v,j⟩
    change (u.val=v.val ∧ i≠j ∨ 0<H.mult _ _) ↔ (u=v ∧ i≠j ∨ 0<H.mult _ _)
    rw [Subtype.ext_iff]
    rfl

theorem pairSet_mem [Fintype V] [Fintype W] {L : LocalGraph V} {H : LocalGraph W} {S : Finset W}
    (mem : S∈L.copySets H) : pairSet S∈EdgeInducibility.copySets L.matched H.matched := by
  obtain ⟨e⟩ := mem_copySets.mp mem
  exact (EdgeInducibility.mem_copySets ..).mpr ⟨e.onMatched.trans (restrictMatched H S)⟩

/-- Each local copy supplies all independent choices of one vertex from each of
the two clusters over its vertices in the lower-bound construction. -/
theorem weighted_pairSets [Fintype V] [Fintype W] (L : LocalGraph V) (H : LocalGraph W)
    (w : W×Bool→ℕ) (M : ℕ) (balanced : ∀v,w (v,false)*w (v,true)=M) :
    L.copies H * M^(Fintype.card V) ≤
      ∑ S∈EdgeInducibility.copySets L.matched H.matched, ∏ x∈S,w x := by
  let family := L.copySets H
  have eq {S : Finset W} (hS : S∈family) : ∏x∈pairSet S,w x=M^(Fintype.card V) := by
    obtain ⟨e⟩ := mem_copySets.mp hS
    have card : S.card=Fintype.card V := by simpa using Fintype.card_congr e.vertex.symm
    simp only [pairSet,Finset.prod_product,Fintype.prod_bool,mul_comm (w (_,true)),balanced,prod_const,card]
  have sub : family.image pairSet ⊆ EdgeInducibility.copySets L.matched H.matched := by
    intro S hS
    obtain ⟨T,mem,rfl⟩ := mem_image.mp hS
    exact pairSet_mem mem
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image (fun _ _ _ _ e=>pairSet_injective e)]
  calc
    L.copies H*M^Fintype.card V = ∑ _∈family,M^Fintype.card V := by simp [family,copies]
    _ ≤ _ := Finset.sum_le_sum (fun S hS=>(eq hS).ge)

end
end EdgeInducibility.LocalGraph
