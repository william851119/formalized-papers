import ColorfulKK.TriangleBlowup

namespace ColorfulKK.ColorSizes
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

def widen (G : Graph V 3) (hr : 3≤r) : Graph V r where
  color x y := (G.color x y).map (Fin.castLE hr)
  loopless x := by simp [G.loopless]
  symm x y := congrArg (Option.map (Fin.castLE hr)) (G.symm x y)

omit [DecidableEq V] in
theorem widen_cliques (G : Graph V 3) (hr : 3≤r) (d : ℕ) : (widen G hr).cliques d=G.cliques d := by
  ext S
  simp only [Graph.mem_cliques]
  apply and_congr_right
  intro _
  have inj : Function.Injective (Option.map (Fin.castLE hr)) := Option.map_injective (Fin.castLE_injective hr)
  simp only [Graph.Proper,widen,Option.isSome_map,inj.ne_iff]

omit [DecidableEq V] in
theorem unused (G : Graph V 3) (hr : 4≤r) :
    ((widen G (by omega : 3≤r)).colorEdges (⟨3,by omega⟩ : Fin r))=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S mem
  obtain ⟨_,x,_,y,_,c⟩ := mem_filter.mp mem
  cases h : G.color x y with
  | none => simp [widen,h] at c
  | some a =>
    have e : (Fin.castLE (by omega : 3≤r) a).val=3 := congrArg Fin.val (Option.some.inj (by simpa [widen,h] using c))
    change a.val=3 at e
    omega

/-- For r ≥ 4 an unused color annihilates the proposed product while a
rainbow triangle survives. This refutes every finite multiplier. -/
theorem no_product_bound (r : ℕ) (hr : 4≤r) (C : ℝ) :
    ∃ (G : Graph (Vertices 1 1 1) r),
      C*((∏i,(G.colorEdges i).card:ℕ):ℝ)^(3/(2*(r:ℝ)):ℝ)<(G.cliques 3).card := by
  let base := tripartite 1 1 1
  let G := widen base (by omega : 3≤r)
  have empty : (G.colorEdges ⟨3,by omega⟩).card=0 := congrArg card (unused base hr)
  have zero := prod_eq_zero (f:=fun i=>(G.colorEdges i).card) (mem_univ (⟨3,by omega⟩ : Fin r)) empty
  have non := tripartite_triangles 1 1 1
  have tri : 0<(G.cliques 3).card := by rw [widen_cliques]; exact non
  have rp : (0:ℝ)<r := Nat.cast_pos.mpr (by omega)
  refine ⟨G,?_⟩
  rw [zero,Nat.cast_zero,zero_rpow (by positivity),mul_zero]
  exact_mod_cast tri

end
end ColorfulKK.ColorSizes
