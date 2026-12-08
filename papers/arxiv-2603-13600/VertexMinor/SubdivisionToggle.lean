import VertexMinor.Basic
import VertexMinor.Subdivision

namespace VertexMinor
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V]

namespace ExtendsPath
variable {G : SimpleGraph V} {F : Finset V} {e : V×V} {a b : V}

/-- The first complementation joins b to both roots. -/
theorem middle (h : ExtendsPath G F e a b) (ne : e.1≠e.2) (x : V) (hx : x∈F) :
    (localCompl G a).Adj b x ↔ x=e.1 ∨ x=e.2 := by
  have bx : b≠x := fun eq=>h.second_fresh (eq ▸ hx)
  rw [localCompl_adj G bx,h.first_neighbors x hx,h.second_neighbors x hx]
  have ab := h.link
  by_cases L : x=e.1
  · simp [L,ne,ab]
  · simp [L,ab]

/-- The two complementations toggle precisely one unordered pair among the old vertices. -/
theorem toggle (h : ExtendsPath G F e a b) (ne : e.1≠e.2) {x y : V} (hx : x∈F)
    (hy : y∈F) (xy : x≠y) :
    (atVertices G [a,b]).Adj x y ↔
      (G.Adj x y ↔ ¬((x=e.1 ∧ y=e.2) ∨ (x=e.2 ∧ y=e.1))) := by
  rw [atVertices_cons,atVertices_cons,atVertices_nil,localCompl_adj _ xy,
    h.middle ne x hx,h.middle ne y hy,localCompl_adj _ xy,h.first_neighbors x hx,h.first_neighbors y hy]
  have d₁ : ¬(x=e.1 ∧ y=e.1) := fun t=>xy (t.1.trans t.2.symm)
  have d₂ : ¬(x=e.2 ∧ y=e.2) := fun t=>xy (t.1.trans t.2.symm)
  tauto

end ExtendsPath

private def AgreesOutside (S : Finset V) (E : Finset (V×V)) (I : SimpleGraph V) (H : SimpleGraph S) :=
  ∀ x y : S, x.val<y.val → (x.val,y.val)∉E → (I.Adj x.val y.val ↔ H.Adj x y)

private theorem realize {G : SimpleGraph V} {S R : Finset V} {E : Finset (V×V)}
    (built : Subdivided G S E R) (H : SimpleGraph S) (I : SimpleGraph V)
    (off : ∀ z∈R, ∀ x∈S∪R, G.Adj z x ↔ I.Adj z x)
    (agree : AgreesOutside S E I H) : MinorOn I (S:Set V) H := by
  induction built generalizing I with
  | nil =>
    refine ⟨[],?_⟩
    ext x y
    change I.Adj x.val y.val ↔ H.Adj x y
    rcases lt_trichotomy x.val y.val with l|eq|r
    · exact agree x y l (notMem_empty _)
    · obtain rfl := Subtype.ext eq
      simp
    · rw [adj_comm,adj_comm (G:=H)]
      exact agree y x r (notMem_empty _)
  | @add E R e a b old pair fresh h ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨us,vs,uv⟩ := mem_rootPairs.mp pair
    let U : S := ⟨u,us⟩
    let W : S := ⟨v,vs⟩
    let A := insert a (insert b R)
    have az : a∈A := mem_insert_self ..
    have bz : b∈A := mem_insert_of_mem (mem_insert_self ..)
    have sub : S∪R ⊆ S∪A := Finset.union_subset_union Subset.rfl (by intro x hx; exact mem_insert_of_mem (mem_insert_of_mem hx))
    have path : ExtendsPath I (S∪R) (u,v) a b := {
      first_fresh := h.first_fresh, second_fresh := h.second_fresh,
      link := (off _ az _ (mem_union_right _ bz)).mp h.link,
      first_neighbors := fun x hx => (off _ az _ (sub hx)).symm.trans (h.first_neighbors x hx),
      second_neighbors := fun x hx => (off _ bz _ (sub hx)).symm.trans (h.second_neighbors x hx) }
    have oldOff : ∀ z∈R, ∀x∈S∪R, G.Adj z x ↔ I.Adj z x :=
      fun z hz x hx => off z (mem_insert_of_mem (mem_insert_of_mem hz)) x (sub hx)
    by_cases correct : I.Adj u v ↔ H.Adj U W
    · apply ih I oldOff
      intro x y lt absent
      by_cases eq : (x.val,y.val)=(u,v)
      · have e₁ : x=U := Subtype.ext (congrArg Prod.fst eq)
        have e₂ : y=W := Subtype.ext (congrArg Prod.snd eq)
        subst x; subst y
        exact correct
      · exact agree x y lt (by simp [eq,absent])
    · apply minor_of_complements [a,b]
      apply ih
      · intro z hz x hx
        by_cases eq : z=x
        · subst x; simp
        have outside : z∉S := fun hs=>Finset.disjoint_left.mp old.disjoint hs hz
        have zu : z≠u := fun eq=>outside (eq ▸ us)
        have zv : z≠v := fun eq=>outside (eq ▸ vs)
        have change := path.toggle uv.ne (mem_union_right _ hz) hx eq
        apply (oldOff z hz x hx).trans
        simpa [zu,zv] using change.symm
      · intro x y lt absent
        have change := path.toggle uv.ne (mem_union_left _ x.prop) (mem_union_left _ y.prop) lt.ne
        have rev : ¬(x.val=v ∧ y.val=u) := by rintro ⟨h₁,h₂⟩; rw [h₁,h₂] at lt; exact uv.asymm lt
        by_cases eq : (x.val,y.val)=(u,v)
        · have e₁ : x=U := Subtype.ext (congrArg Prod.fst eq)
          have e₂ : y=W := Subtype.ext (congrArg Prod.snd eq)
          subst x; subst y
          change (atVertices I [a,b]).Adj u v ↔ H.Adj U W
          change (atVertices I [a,b]).Adj u v ↔ (I.Adj u v ↔ ¬((u=u ∧ v=v) ∨ _)) at change
          simp at change
          tauto
        · have no : ¬(x.val=u ∧ y.val=v) := fun v=>eq (Prod.ext v.1 v.2)
          have pre := agree x y lt (by simp [eq,absent])
          apply Iff.trans _ pre
          simpa [no,rev] using change

/-- Lemma A.2. Independent toggles produce every prescribed graph on the original roots. -/
theorem lemmaA_2 {G : SimpleGraph V} {S R : Finset V} (clean : CleanSubdivision G S R)
    (H : SimpleGraph S) : MinorOn G (S:Set V) H := by
  obtain ⟨_,C,_,built,_⟩ := clean
  apply realize built H G (fun _ _ _ _=>Iff.rfl)
  intro x y lt absent
  exact (absent (mem_rootPairs.mpr ⟨x.prop,y.prop,lt⟩)).elim

theorem universal_of_good {G : SimpleGraph V} {k : ℕ} (good : Good G k) : Universal G k := by
  intro S hs H
  obtain ⟨R,sub,_⟩ := lemmaA_4 good S hs
  exact lemmaA_2 sub H

def CommonNeighborSets (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ F : Finset V, F.card=r → ∃ z∉F, ∀x∈F, G.Adj z x

/-- In the dense case, complementation at a common neighbor realizes the complement
of the entire subdivision before the individual paths are toggled. -/
theorem universal_of_good_complement {G : SimpleGraph V} {k : ℕ} (good : Good Gᶜ k)
    (common : CommonNeighborSets G (k^2)) : Universal G k := by
  intro S count H
  obtain ⟨R,⟨_,C,sub,built,_⟩,size⟩ := lemmaA_4 good S count
  obtain ⟨z,_,adj⟩ := common (S∪R) size
  apply minor_of_complements [z]
  apply realize built
  · intro v hv x hx
    change Gᶜ.Adj v x ↔ (localCompl G z).Adj v x
    by_cases eq : v=x
    · subst x; simp
    rw [localCompl_adj _ eq]
    have vz := adj _ (mem_union_right _ (sub hv))
    have xz := adj _ (Finset.union_subset_union Subset.rfl sub hx)
    simp [SimpleGraph.compl_adj,eq,vz,xz]
  · intro x y lt absent
    exact (absent (mem_rootPairs.mpr ⟨x.prop,y.prop,lt⟩)).elim

end
end VertexMinor
