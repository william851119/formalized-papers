import EdgeInducibility.LocalPath

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : LocalGraph V}

theorem Wedge.copy {c u v : V} (h : G.Wedge c u v) : {c,u,v}∈copySets pathThree G := by
  obtain ⟨a,negative⟩ := h.negative
  obtain ⟨b,positive⟩ := h.positive
  let S : Finset V := {c,u,v}
  let f : Fin 3→S := ![⟨u,by simp [S]⟩,⟨c,by simp [S]⟩,⟨v,by simp [S]⟩]
  have injective : Function.Injective f := by
    intro i j eq
    have e := congrArg Subtype.val eq
    fin_cases i <;> fin_cases j <;>
      simp_all [f,negative.ne,positive.ne,h.ends_ne,Ne.symm negative.ne,Ne.symm positive.ne,Ne.symm h.ends_ne]
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  let signs : Fin 3→Bool≃Bool := ![align true a,Equiv.refl _,align false b]
  change S∈copySets pathThree G
  apply mem_copySets.mpr
  refine ⟨⟨Equiv.ofBijective f ⟨injective,onto⟩,signs,?_⟩⟩
  intro x y i j
  change pathThree.mult (x,i) (y,j)=G.mult ((f x).val,signs x i) ((f y).val,signs y j)
  have negR := negative.reverse
  have posR := positive.reverse
  have missing := h.missing
  have missingR := h.missing.reverse
  fin_cases x <;> fin_cases y
  · change pathThree.mult (0,i) (0,j)=G.mult (u,align true a i) (u,align true a j)
    rw [G.loopless]
    cases i <;> cases j <;> decide
  · change pathThree.mult (0,i) (1,j)=G.mult (u,align true a i) (c,id j)
    rw [negR]
    cases a <;> cases b <;> cases i <;> cases j <;> decide
  · change pathThree.mult (0,i) (2,j)=G.mult (u,align true a i) (v,align false b j)
    rw [missing]
    cases i <;> cases j <;> decide
  · change pathThree.mult (1,i) (0,j)=G.mult (c,id i) (u,align true a j)
    rw [negative]
    cases a <;> cases b <;> cases i <;> cases j <;> decide
  · change pathThree.mult (1,i) (1,j)=G.mult (c,id i) (c,id j)
    rw [G.loopless]
    cases i <;> cases j <;> decide
  · change pathThree.mult (1,i) (2,j)=G.mult (c,id i) (v,align false b j)
    rw [positive]
    cases a <;> cases b <;> cases i <;> cases j <;> decide
  · change pathThree.mult (2,i) (0,j)=G.mult (v,align false b i) (u,align true a j)
    rw [missingR]
    cases i <;> cases j <;> decide
  · change pathThree.mult (2,i) (1,j)=G.mult (v,align false b i) (c,id j)
    rw [posR]
    cases a <;> cases b <;> cases i <;> cases j <;> decide
  · change pathThree.mult (2,i) (2,j)=G.mult (v,align false b i) (v,align false b j)
    rw [G.loopless]
    cases i <;> cases j <;> decide

omit [Fintype V] in
/-- The underlying vertex set determines both the middle and its two
neighbors, distinguished by their signs there. -/
theorem Wedge.triple_injective {c u v d x y : V} (h : G.Wedge c u v) (h' : G.Wedge d x y)
    (eq : ({c,u,v}:Finset V)={d,x,y}) : c=d ∧ u=x ∧ v=y := by
  obtain ⟨i,neg⟩ := h.negative
  obtain ⟨j,pos⟩ := h.positive
  obtain ⟨i',neg'⟩ := h'.negative
  obtain ⟨j',pos'⟩ := h'.positive
  have mem (z : V) := Finset.ext_iff.mp eq z
  simp only [mem_insert,mem_singleton] at mem
  have cu := neg.ne
  have cv := pos.ne
  have uv := h.ends_ne
  have dx := neg'.ne
  have dy := pos'.ne
  have xy := h'.ends_ne
  have miss := h'.missing
  have miss' := miss.reverse
  have not1 := neg.not_null
  have not2 := pos.not_null
  have middle : c=d := by
    have C := (mem c).mp (Or.inl rfl)
    have D := (mem d).mpr (Or.inl rfl)
    have U := (mem u).mp (Or.inr (Or.inl rfl))
    have V' := (mem v).mp (Or.inr (Or.inr rfl))
    grind
  subst d
  have z := (mem u).mp (Or.inr (Or.inl rfl))
  have nx : u≠y := by
    rintro rfl
    exact Bool.false_ne_true (neg.unique pos').1
  have ux : u=x := by grind
  exact ⟨rfl,ux,by have := (mem v).mp (Or.inr (Or.inr rfl)); grind⟩

end
end EdgeInducibility.LocalGraph
