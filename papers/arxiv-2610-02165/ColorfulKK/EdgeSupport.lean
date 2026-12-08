import ColorfulKK.EqualityInput
import ColorfulKK.AffinePlane

namespace ColorfulKK.Graph
open Finset CliquePowers
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

theorem mem_directed_iff (x y : V) : (x,y)∈G.directed ↔ (G.color x y).isSome=true := by
  constructor
  · intro h
    obtain ⟨s,hs,mem⟩ := mem_biUnion.mp h
    obtain ⟨xs,ys,ne⟩ := mem_offDiag.mp mem
    exact (G.mem_cliques.mp hs).2.1 _ xs _ ys ne
  · intro h
    have ne : x≠y := by rintro rfl; simp [G.loopless] at h
    have proper : G.Proper {x,y} := by
      constructor
      · intro u hu v hv diff
        simp only [mem_insert,mem_singleton] at hu hv
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact (diff rfl).elim | exact h | exact G.symm _ _ ▸ h
      · intro u hu v hv w hw a b c
        simp only [mem_insert,mem_singleton] at hu hv hw
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> tauto
    exact mem_biUnion.mpr ⟨{x,y},G.mem_cliques.mpr ⟨card_pair ne,proper⟩,mem_offDiag.mpr
      ⟨mem_insert_self ..,mem_insert_of_mem (mem_singleton_self _),ne⟩⟩

omit [DecidableEq V] in
theorem rainbow_of_sample (a : G.Sample 3) : G.Rainbow (G.vertex 0 a) (G.vertex 1 a) (G.vertex 2 a) := by
  refine ⟨G.vertices_ne a (by decide),G.vertices_ne a (by decide),G.vertices_ne a (by decide),
    G.colored a (by decide),G.colored a (by decide),G.colored a (by decide),G.proper_at a (by decide) (by decide) (by decide),?_,?_⟩
  · rw [G.symm (G.vertex 0 a)]
    exact G.proper_at a (by decide : (1:Fin 3)≠0) (by decide : (1:Fin 3)≠2) (by decide)
  · rw [G.symm (G.vertex 0 a),G.symm (G.vertex 1 a)]
    exact G.proper_at a (by decide : (2:Fin 3)≠0) (by decide : (2:Fin 3)≠1) (by decide)

theorem sample_of_rainbow {x y z : V} (rb : G.Rainbow x y z) :
    ∃a : G.Sample 3,G.vertex 0 a=x ∧ G.vertex 1 a=y ∧ G.vertex 2 a=z := by
  obtain ⟨xy,xz,yz,cxy,cxz,cyz,left,mid,right⟩ := rb
  let f : Fin 3→V := ![x,y,z]
  have inj : Function.Injective f := by intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | exact (xy eq).elim | exact (xy eq.symm).elim | exact (xz eq).elim | exact (xz eq.symm).elim | exact (yz eq).elim | exact (yz eq.symm).elim
  let a := Ordered.ofEmbedding (⟨f,inj⟩ : Fin 3 ↪ V)
  have param (v : V) (hv : v∈a.1.val) : ∃i, f i=v := by
    obtain ⟨i,eq⟩ := a.2.surjective ⟨v,hv⟩
    exact ⟨i,congrArg Subtype.val eq⟩
  have proper : G.Proper a.1.val := by
    constructor
    · intro v hv w hw diff
      obtain ⟨i,rfl⟩ := param v hv
      obtain ⟨j,rfl⟩ := param w hw
      change f i≠f j at diff
      fin_cases i <;> fin_cases j <;> first
        | exact (diff rfl).elim
        | simp [f,G.symm y x,G.symm z x,G.symm z y]; first | exact cxy | exact cxz | exact cyz
    · intro v hv w hw u hu a' b' c'
      obtain ⟨i,rfl⟩ := param v hv
      obtain ⟨j,rfl⟩ := param w hw
      obtain ⟨k,rfl⟩ := param u hu
      change f i≠f j at a'
      change f i≠f k at b'
      change f j≠f k at c'
      fin_cases i <;> fin_cases j <;> fin_cases k <;> first
        | exact (a' rfl).elim
        | exact (b' rfl).elim
        | exact (c' rfl).elim
        | simp [f,G.symm y x,G.symm z x,G.symm z y]
          first | exact left | exact mid | exact right | exact Ne.symm left | exact Ne.symm mid | exact Ne.symm right
  exact ⟨⟨⟨a.1.val,G.mem_cliques.mpr ⟨(mem_powersetCard.mp a.1.prop).2,proper⟩⟩,a.2⟩,rfl,rfl,rfl⟩

end
end ColorfulKK.Graph
