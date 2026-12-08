import EdgeInducibility.LocalDensity
import EdgeInducibility.Counts

namespace EdgeInducibility.Pinch
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} (H : SimpleGraph W)

def endpoint (e : H.edgeSet) (b : Bool) : W := if b then e.val.out.2 else e.val.out.1

private theorem orient (a : Bool→W) (e : H.edgeSet) (eq : e.val=s(a false,a true)) :
    ∃ σ : Bool ≃ Bool, ∀ b, endpoint H e (σ b)=a b := by
  have h : s(e.val.out.1,e.val.out.2)=s(a false,a true) := e.val.out_eq.trans eq
  rcases Sym2.eq_iff.mp h with h|h
  · exact ⟨Equiv.refl _,by intro b; cases b <;> simp [endpoint,h.1,h.2]⟩
  · exact ⟨Equiv.swap false true,by intro b; cases b <;> simp [endpoint,h.1,h.2]⟩

/-- The signed auxiliary host on the individual edges of H in Theorem 4.12. -/
def host : LocalGraph H.edgeSet where
  mult x y := if (∀z∈x.1.val,z∉y.1.val) ∧ H.Adj (endpoint H x.1 x.2) (endpoint H y.1 y.2) then 1 else 0
  symm x y := by
    congr 1
    exact propext ⟨fun h=>⟨fun z hy hx=>h.1 z hx hy,h.2.symm⟩,
      fun h=>⟨fun z hx hy=>h.1 z hy hx,h.2.symm⟩⟩
  loopless e i j := by
    simp only [ite_eq_right_iff]
    exact fun h=>False.elim (h.1 _ (Sym2.out_fst_mem _) (Sym2.out_fst_mem _))

/-- Recovering the original endpoints makes the map on copy sets injective. -/
def covered (P : Finset H.edgeSet) : Finset W := P.biUnion (fun e=>e.val.toFinset)

variable [Fintype V] (L : LocalGraph V) {S : Finset W}

/-- The finite content of the pinching map. The isomorphism on one induced copy
indexes its vertices by the two endpoints of each matched edge. -/
theorem encode_copy (f : (V×Bool) ≃ S)
    (vertical : ∀u,H.Adj (f (u,false)).val (f (u,true)).val)
    (cross : ∀u v,u≠v → ∀i j,L.mult (u,i) (v,j)=
      if H.Adj (f (u,i)).val (f (v,j)).val then 1 else 0) :
    ∃ P : Finset H.edgeSet, Nonempty (L.Iso ((host H).restrict P)) ∧ covered H P=S := by
  let e (v : V) : H.edgeSet := ⟨s((f (v,false)).val,(f (v,true)).val),vertical v⟩
  let P := univ.image e
  have distinct {u v : V} (ne : u≠v) : ∀z∈(e u).val,z∉(e v).val := by
    intro z zu zv
    rw [show (e u).val=s((f (u,false)).val,(f (u,true)).val) from rfl,Sym2.mem_iff] at zu
    rw [show (e v).val=s((f (v,false)).val,(f (v,true)).val) from rfl,Sym2.mem_iff] at zv
    rcases zu with zu|zu <;> rcases zv with zv|zv <;>
      exact ne (congrArg Prod.fst (f.injective (Subtype.ext (zu.symm.trans zv))))
  have inj : Function.Injective e := by
    intro u v eq
    by_contra ne
    have z := Sym2.out_fst_mem (e u).val
    exact distinct ne _ z (eq ▸ z)
  let g (u : V) : P := ⟨e u,mem_image.mpr ⟨u,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ h=>inj (congrArg Subtype.val h),?_⟩
    intro v
    obtain ⟨u,_,hu⟩ := mem_image.mp v.prop
    exact ⟨u,Subtype.ext hu⟩
  choose σ hσ using fun u=>orient H (fun i=>(f (u,i)).val) (e u) rfl
  refine ⟨P,⟨⟨Equiv.ofBijective g bij,σ,?_⟩⟩,?_⟩
  · intro u v i j
    by_cases eq : u=v
    · subst v
      rw [L.loopless,LocalGraph.loopless]
    · change L.mult _ _ = if (∀z∈(e u).val,z∉(e v).val) ∧
        H.Adj (endpoint H (e u) (σ u i)) (endpoint H (e v) (σ v j)) then 1 else 0
      have dis : (∀z∈(e u).val,z∉(e v).val)=True := eq_true (distinct eq)
      simpa only [dis,true_and,hσ] using cross u v eq i j
  · ext z
    constructor
    · intro hz
      obtain ⟨E,hE,mem⟩ := mem_biUnion.mp hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hE
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp mem) with h|h
      · exact h ▸ (f (u,false)).prop
      · exact h ▸ (f (u,true)).prop
    · intro hz
      obtain ⟨⟨u,b⟩,eq⟩ := f.surjective ⟨z,hz⟩
      refine mem_biUnion.mpr ⟨e u,mem_image.mpr ⟨u,mem_univ _,rfl⟩,Sym2.mem_toFinset.mpr ?_⟩
      have val := congrArg Subtype.val eq
      cases b
      · exact Sym2.mem_iff.mpr (Or.inl val.symm)
      · exact Sym2.mem_iff.mpr (Or.inr val.symm)

end
end EdgeInducibility.Pinch
