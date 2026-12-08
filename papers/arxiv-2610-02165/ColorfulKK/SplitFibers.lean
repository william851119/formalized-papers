import ColorfulKK.CellPalette
import ColorfulKK.Classes

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

def splitFiber (i : Fin 3) (a : Ω G) (c : Mark r) :=
  (fiber G i a).filter fun v=>marker G i a v=c

omit [DecidableEq V] in
theorem focus_twice (i : Fin 3) (a : Ω G) : focus G i (focus G i a)=a := by
  apply Ordered.tuple_distinguishes
  funext j
  simp only [focus,Ordered.reindex_tuple,Equiv.swap_apply_self]

omit [DecidableEq V] in
private theorem equal_marks (i : Fin 3) (a : Ω G) (v w : V)
    (eq : decode G i a (marker G i a v)=decode G i a (marker G i a w)) :
    marker G i a v=marker G i a w := by
  fin_cases i
  · rfl
  · exact Prod.ext (congrArg (fun z : Refined V r=>z.2.2) eq) rfl
  · exact Prod.ext (congrArg (fun z : Refined V r=>z.2.2) eq) (congrArg (fun z : Refined V r=>z.2.1) eq)

theorem splitFiber_eq (i : Fin 3) (a b : Ω G)
    (hb : look G i a=coarse i (look G 0 b)) :
    splitFiber G i a (marker G i a (G.vertex 0 b))=fiber G 0 b := by
  ext v
  simp only [splitFiber,mem_filter,mem_fiber]
  constructor
  · rintro ⟨⟨x,obs,rfl⟩,tag⟩
    let z := focus G i x
    have zz : focus G i z=x := focus_twice G i x
    have vx : G.vertex i x=G.vertex 0 z := zz ▸ focus_vertex G i z
    have lz : look G i a=coarse i (look G 0 z) := obs.trans (zz ▸ coarse_focus G i z)
    refine ⟨z,?_,vx.symm⟩
    rw [←decode_hit G i a b hb,←decode_hit G i a z lz,←vx,tag]
  · rintro ⟨z,obs,rfl⟩
    have lz : look G i a=coarse i (look G 0 z) := hb.trans (congrArg (coarse i) obs)
    refine ⟨⟨focus G i z,lz.trans (coarse_focus G i z).symm,focus_vertex G i z⟩,?_⟩
    apply equal_marks
    exact (decode_hit G i a z lz).trans (obs.symm.trans (decode_hit G i a b hb).symm)

end
end ColorfulKK.Triangle
