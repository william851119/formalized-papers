import BrownErdosSos.Components
import BrownErdosSos.RamseyRepresentatives
import BrownErdosSos.TripleFamily

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H B : Graph V} {k : ℕ}

def Deficient (B : Graph V) (k : ℕ) := 2≤B.card ∧ B.card<k ∧ (vertices B).card≤B.card+1

structure MaximalDefect (H B : Graph V) (k : ℕ) : Prop where
  sub : B⊆H
  bad : Deficient B k
  maximal : ∀ G⊆H,Deficient G k→G.card≤B.card

theorem defect_or_strict (f : Free H (k+2) k) :
    StrictFree H (3-2) 2 k ∨ ∃B,MaximalDefect H B k := by
  classical
  by_cases h : ∃B⊆H,Deficient B k
  · obtain ⟨B,sub,bad⟩ := h
    let D := H.powerset.filter fun F=>Deficient F k
    have ne : D.Nonempty := ⟨B,mem_filter.mpr ⟨mem_powerset.mpr sub,bad⟩⟩
    obtain ⟨G,hg,large⟩ := D.exists_max_image card ne
    obtain ⟨inc,defect⟩ := mem_filter.mp hg
    exact Or.inr ⟨G,mem_powerset.mp inc,defect,fun A ha da=>large A (mem_filter.mpr ⟨mem_powerset.mpr ha,da⟩)⟩
  · refine Or.inl ⟨by simpa using f,?_⟩
    intro l lo hi C ch cs
    by_contra! short
    exact h ⟨C,ch,cs ▸ lo,cs ▸ hi,by simpa [cs] using short⟩

theorem defect_vertices (un : Uniform H 3) (b : MaximalDefect H B k) :
    4≤(vertices B).card := by
  obtain ⟨e,he,g,hg,ne⟩ := one_lt_card.mp b.bad.1
  have ec := un e (b.sub he)
  have gc := un g (b.sub hg)
  by_contra! small
  have one := eq_of_subset_of_card_le (edge_subset_vertices he) (by omega)
  have two := eq_of_subset_of_card_le (edge_subset_vertices hg) (by omega)
  exact ne (one.trans two.symm)

private theorem vertex_union (B C : Graph V) : vertices (B∪C)=vertices B∪vertices C := by
  ext x
  simp [vertices]
  grind

/-- A batch joins the maximal deficient core either to make k prohibited
edges or, if smaller, to make a larger deficient core. -/
theorem no_extension (f : Free H (k+2) k) (b : MaximalDefect H B k) {C : Graph V}
    (inc : C⊆H) (dis : Disjoint B C) (pos : 0<C.card) (fit : B.card+C.card≤k)
    (low : (vertices C\vertices B).card≤C.card)
    : False := by
  have sub : B∪C⊆H := union_subset b.sub inc
  have size := card_union_of_disjoint dis
  have v := card_sdiff_add_card (vertices C) (vertices B)
  rw [union_comm,←vertex_union] at v
  obtain ⟨many,small,old⟩ := b.bad
  by_cases eq : B.card+C.card=k
  · have impossible := f (B∪C) sub (size.trans eq)
    omega
  · have grow := b.maximal (B∪C) sub ⟨by omega,by omega,by omega⟩
    omega

theorem no_full_extension (f : Free H (k+2) k) (b : MaximalDefect H B k) {C : Graph V}
    (inc : C⊆H) (dis : Disjoint B C) (fit : B.card+C.card=k)
    (low : (vertices C\vertices B).card≤C.card+1) : False := by
  have v := card_sdiff_add_card (vertices C) (vertices B)
  rw [union_comm,←vertex_union] at v
  have impossible := f (B∪C) (union_subset b.sub inc) ((card_union_of_disjoint dis).trans fit)
  have old := b.bad.2.2
  omega

def remains (H B : Graph V) := H.filter fun e=>Disjoint e (vertices B)
def touching (H B : Graph V) := (H\B).filter fun e=>¬Disjoint e (vertices B)
def project (B : Graph V) (e : Finset V) := e\vertices B

theorem touch_data {e : Finset V} (he : e∈touching H B) :
    e∈H ∧ e∉B ∧ (e∩vertices B).Nonempty := by
  obtain ⟨off,near⟩ := mem_filter.mp he
  exact ⟨(mem_sdiff.mp off).1,(mem_sdiff.mp off).2,not_disjoint_iff_nonempty_inter.mp near⟩

theorem project_size (un : Uniform H 3) (f : Free H (k+2) k) (b : MaximalDefect H B k)
    {e} (he : e∈touching H B) : (project B e).card=2 := by
  obtain ⟨inH,off,near⟩ := touch_data he
  have ec := un e inH
  have touch := card_pos.mpr near
  have count := card_sdiff_add_card_inter e (vertices B)
  have pos := b.bad.2.1
  change (e\vertices B).card=2
  by_contra wrong
  apply no_extension f b (C:={e}) (singleton_subset_iff.mpr inH) (by simpa using off)
    (by simp) (by simp; omega)
  simp only [vertices_singleton,card_singleton]
  omega

theorem two_fit (un : Uniform H 3) (f : Free H (k+2) k) (b : MaximalDefect H B k)
    {e} (he : e∈touching H B) : B.card+2≤k := by
  have pos := b.bad.2.1
  obtain ⟨inH,off,_⟩ := touch_data he
  by_contra! room
  apply no_full_extension f b (C:={e}) (singleton_subset_iff.mpr inH) (by simpa using off)
    (by simp; omega)
  have size := project_size un f b he
  simpa [project] using size.le

theorem project_inj (un : Uniform H 3) (f : Free H (k+2) k) (b : MaximalDefect H B k) :
    Set.InjOn (project B) (touching H B) := by
  intro e he g hg eq
  by_contra ne
  obtain ⟨eH,eb,_⟩ := touch_data he
  obtain ⟨gH,gb,_⟩ := touch_data hg
  have C : ({e,g} : Graph V)⊆H := insert_subset eH (singleton_subset_iff.mpr gH)
  have dis : Disjoint B ({e,g} : Graph V) := by simp [eb,gb]
  apply no_extension f b C dis (by simp [ne]) (by simpa [ne] using two_fit un f b he)
  have out : vertices ({e,g} : Graph V)\vertices B=project B e := by
    simp only [vertices_insert,vertices_singleton,union_sdiff_distrib]
    change project B e ∪ project B g=_
    rw [eq,union_self]
  rw [out,project_size un f b he,card_pair ne]

end
end BrownErdosSos.Triple
