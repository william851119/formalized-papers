import NearlyEven.ChildGraph
import NearlyEven.PrivateBlocks
import NearlyEven.BlockEvents

namespace NearlyEven.BlockPartition
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n s b m : ℕ}
variable {J : Instance V p n} {F : Finset (Finset V)}

/-- After fixing the shared coordinates, child i depends only on its own block. -/
theorem child_depends (D : BlockPartition J.B s b m) (i : Fin b)
    (spec : ChildSpec J D.A (D.block i) (D.other i) F) :
    Depends (privateBlock D.A (D.block i) ∪ (univ \ privateUnion D.A D.block))
      (fun ω=>(spec.child ω).fails (ChildSpec.childTape J D.A (D.block i) (D.other i) ω)) := by
  intro ω η same
  have shared (c) (hc : c∉privateUnion D.A D.block) : ω c=η c :=
    same c (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hc⟩))
  have own (c) (hc : c∈privateBlock D.A (D.block i)) : ω c=η c := same c (mem_union_left _ hc)
  have sameEdge (u v : V) (ne : u≠v) (off : Sum.inl (pair u v ne)∉privateUnion D.A D.block) :
      edgeBit (J.graph ω) u v=edgeBit (J.graph η) u v := by
    change encode (J.graph ω) (pair u v ne)=encode (J.graph η) (pair u v ne)
    rw [Scan.encode_graph,Scan.encode_graph,shared _ off]
  apply spec.child_fails_congr
  · intro u hu v hv
    by_cases ne : u=v
    · subst v; simp
    have eq := sameEdge u v ne (D.private_AA _ rfl hu hv)
    have read (G : SimpleGraph V) : edgeBit G u v=1 ↔ G.Adj u v := by simp [edgeBit]
    rw [←read,←read,eq]
  · intro u v ne outer
    let e := ChildSpec.edgeUp _ (pair u v ne)
    apply own (.inl e)
    apply (private_edge e (rfl : e.val=s(u.val,v.val))).mpr
    by_cases ha : u.val∈D.A
    · exact Or.inr ⟨(mem_union.mp v.prop).resolve_left (fun h=>outer ⟨ha,h⟩),u.prop⟩
    · exact Or.inl ⟨(mem_union.mp u.prop).resolve_left ha,v.prop⟩
  · intro v hv
    have adj (w) (hw : w∈J.X∪D.other i) : edgeBit (J.graph ω) v.val w=edgeBit (J.graph η) v.val w := by
      by_cases eq : v.val=w
      · rw [eq]; simp
      apply sameEdge _ _ eq
      rcases mem_union.mp hw with hx|hd
      · exact D.private_XB J.disjoint _ (Sym2.eq_swap : s(v.val,w)=s(w,v.val)) hx
      · obtain ⟨j,ne,hj⟩ := D.mem_other.mp hd
        exact D.private_cross _ ne.symm rfl hv hj
    have parity := sum_congr rfl adj
    simp only [ChildSpec.childTape,Sum.elim_inr,if_pos hv,ChildSpec.shift]
    rw [own (.inr v.val) (private_bit.mpr hv),parity]

end
end NearlyEven.BlockPartition
