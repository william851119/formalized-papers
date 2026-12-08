import GraphPolyNormal.MinorLeaf

namespace GraphPolyNormal.ForestDet
open Finset Matrix
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (d : V→ℝ)

theorem leaf_expansion {S : Finset V} {v w : V} (hv : v∈S) (hw : w∈S)
    (adj : G.Adj v w) (only : ∀u∈S,G.Adj v u→u=w) :
    minor (matrix G d) S = d v*minor (matrix G d) (S.erase v) -
      minor (matrix G d) ((S.erase v).erase w) := by
  let M := matrix G d
  let T := S.erase v
  let a : ↥S := ⟨v,hv⟩
  let K := M.submatrix (fun x:↥S=>x.val) (fun x:↥S=>x.val)
  let δ (u j : V) : ℝ := if j=u then 1 else 0
  let A := M.updateRow v (δ v)
  let B := M.updateRow v (δ w)
  have ne := adj.ne
  have splitRow : K a = d v • (fun x:↥S=>δ v x.val) + (fun x:↥S=>δ w x.val) := by
    funext x
    by_cases xv : x.val=v
    · simp [K,a,M,matrix,δ,xv,ne]
    by_cases xw : x.val=w
    · simp [K,a,M,matrix,δ,xw,ne,ne.symm,adj]
    have off : ¬G.Adj v x.val := fun h=>xw (only _ x.prop h)
    simp [K,a,M,matrix,δ,xw,xv,Ne.symm xv,off]
  have decomp : minor M S=d v*minor A S+minor B S := by
    rw [minor_update M hv,minor_update M hv]
    change K.det=d v*(K.updateRow a _).det+(K.updateRow a _).det
    rw [←det_updateRow_smul,←det_updateRow_add,←splitRow,updateRow_eq_self]
  have diagA : A v v=1 := by simp [A,δ]
  have diagRest : minor A S=minor M T := by
    rw [minor_row A hv (fun j _ jv=>by simp [A,δ,jv]),diagA,one_mul]
    apply minor_congr
    intro i hi j _
    simp [A,(mem_erase.mp hi).1]
  let N := B.submatrix id (Equiv.swap v w)
  have diagN : N v v=1 := by simp [N,B,δ]
  have cut : minor N S=minor N T := by
    rw [minor_row N hv _,diagN,one_mul]
    intro j _ jv
    by_cases jw : j=w
    · simp [N,B,δ,jw,ne]
    · simp [N,B,δ,Equiv.swap_apply_of_ne_of_ne jv jw,jw]
  have wt : w∈T := mem_erase.mpr ⟨ne.symm,hw⟩
  have diagW : N w w=1 := by simp [N,B,δ,M,matrix,ne.symm,adj.symm]
  have cutW : minor N T=minor M (T.erase w) := by
    rw [minor_col N wt _,diagW,one_mul]
    · apply minor_congr
      intro i hi j hj
      have iv := (mem_erase.mp (mem_erase.mp hi).2).1
      have jv := (mem_erase.mp (mem_erase.mp hj).2).1
      simp [N,B,Equiv.swap_apply_of_ne_of_ne jv (mem_erase.mp hj).1,iv]
    · intro i hi iw
      obtain ⟨iv,ins⟩ := mem_erase.mp hi
      have off : ¬G.Adj i v := fun h=>iw (only _ ins h.symm)
      simp [N,B,M,matrix,iv,off]
  have swap : minor N S= -minor B S := minor_swap_cols B hv hw ne
  change minor M S=d v*minor M T-minor M (T.erase w)
  rw [decomp,diagRest,←cutW,←cut,swap]
  ring

end
end GraphPolyNormal.ForestDet
