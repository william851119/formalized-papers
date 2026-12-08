import KKEntropy.RainbowGraph

namespace KKEntropy.Rainbow
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem erase_faces {x a b : V} (xa : x≠a) (xb : x≠b) (ab : a≠b) :
    ({x,a,b}:Finset V).erase x={a,b} ∧ ({x,a,b}:Finset V).erase a={x,b} ∧
      ({x,a,b}:Finset V).erase b={x,a} := by
  refine ⟨?_,?_,?_⟩ <;> ext v <;> simp only [mem_erase,mem_insert,mem_singleton] <;> grind

theorem mem_triangles_iff_faces (C : Coloring V) (S : Finset V) :
    S∈triangles C ↔ S.card=3 ∧ ∀ i : Fin 3, ∃ v∈S, C (S.erase v)=some i := by
  constructor
  · intro hS
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hS
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨⟨a,b⟩,hr,rfl⟩ := mem_image.mp he
    obtain ⟨p,red⟩ := mem_filter.mp hr
    obtain ⟨g,b'⟩ := mem_product.mp p
    have ⟨ax,gr⟩ := (mem_neighbors ..).mp g
    have ⟨bx,bl⟩ := (mem_neighbors ..).mp b'
    have ab : a≠b := cross_ne p
    obtain ⟨ex,ea,eb⟩ := erase_faces ax.symm bx.symm ab
    refine ⟨by simp [ax.symm,bx.symm,ab],?_⟩
    intro i
    fin_cases i
    · exact ⟨x,mem_insert_self ..,(congrArg C ex).trans red⟩
    · exact ⟨b,by simp,(congrArg C eb).trans gr⟩
    · exact ⟨a,by simp,(congrArg C ea).trans bl⟩
  · rintro ⟨sz,faces⟩
    obtain ⟨x,hx,red⟩ := faces 0
    obtain ⟨b,hb,green⟩ := faces 1
    obtain ⟨a,ha,blue⟩ := faces 2
    have xa : x≠a := by rintro rfl; rw [red] at blue; contradiction
    have xb : x≠b := by rintro rfl; rw [red] at green; contradiction
    have ab : a≠b := by rintro rfl; rw [blue] at green; contradiction
    have eq : ({x,a,b}:Finset V)=S := eq_of_subset_of_card_le
      (insert_subset hx (insert_subset ha (singleton_subset_iff.mpr hb))) (by simp [xa,xb,ab,sz])
    subst S
    obtain ⟨ex,ea,eb⟩ := erase_faces xa xb ab
    rw [ex] at red
    rw [ea] at blue
    rw [eb] at green
    have pair : (a,b)∈redCross C x := mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_neighbors ..).mpr ⟨xa.symm,green⟩,(mem_neighbors ..).mpr ⟨xb.symm,blue⟩⟩,red⟩
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨{a,b},mem_image.mpr ⟨(a,b),pair,rfl⟩,rfl⟩⟩

end
end KKEntropy.Rainbow
