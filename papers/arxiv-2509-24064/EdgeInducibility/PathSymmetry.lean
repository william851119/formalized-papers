import EdgeInducibility.Counts
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.Rev

namespace EdgeInducibility
open SimpleGraph
open scoped Classical
noncomputable section

def pathReverse (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [pathGraph_adj]
    change (n-(a.val+1)+1=n-(b.val+1) ∨ n-(b.val+1)+1=n-(a.val+1)) ↔ _
    have := a.isLt
    have := b.isLt
    omega

private theorem path_increasing {k : ℕ} (hk : 2≤k) (e : pathGraph k ≃g pathGraph k)
    (first : (e ⟨0,by omega⟩).val<(e ⟨1,by omega⟩).val) : e=RelIso.refl _ := by
  have step (j : ℕ) (hj : j+1<k) : (e ⟨j,by omega⟩).val+1=(e ⟨j+1,hj⟩).val := by
    induction j with
    | zero =>
      have h := pathGraph_adj.mp (e.map_rel_iff.mpr (pathGraph_adj.mpr
        (Or.inl rfl) : (pathGraph k).Adj ⟨0,by omega⟩ ⟨1,hj⟩))
      change (e ⟨0,by omega⟩).val+1=(e ⟨1,hj⟩).val ∨ (e ⟨1,hj⟩).val+1=(e ⟨0,by omega⟩).val at h
      exact h.resolve_right (fun back=> (Nat.not_lt_of_ge (back ▸ Nat.le_succ (e ⟨1,hj⟩).val)) first)
    | succ j ih =>
      have prev := ih (by omega)
      have h := pathGraph_adj.mp (e.map_rel_iff.mpr (pathGraph_adj.mpr
        (Or.inl rfl) : (pathGraph k).Adj ⟨j+1,by omega⟩ ⟨j+1+1,hj⟩))
      have ne : (e ⟨j,by omega⟩).val≠(e ⟨j+1+1,hj⟩).val := by
        intro eq
        have := congrArg Fin.val (e.injective (Fin.ext eq))
        change j=j+1+1 at this
        omega
      omega
  have value (j : ℕ) (hj : j<k) : (e ⟨j,hj⟩).val=(e ⟨0,by omega⟩).val+j := by
    induction j with
    | zero => simp
    | succ j ih => have := step j hj; have := ih (by omega); omega
  have endValue := value (k-1) (by omega)
  have last := (e ⟨k-1,by omega⟩).isLt
  have zero : (e ⟨0,by omega⟩).val=0 := by omega
  apply RelIso.ext
  rintro ⟨j,hj⟩
  apply Fin.ext
  change (e ⟨j,hj⟩).val=j
  rw [value j hj,zero,zero_add]

theorem path_aut (k : ℕ) (hk : 2≤k) : aut (pathGraph k)=2 := by
  let zero : Fin k := ⟨0,by omega⟩
  let one : Fin k := ⟨1,by omega⟩
  have classifies (e : pathGraph k ≃g pathGraph k) : e=RelIso.refl _ ∨ e=pathReverse k := by
    by_cases up : (e zero).val<(e one).val
    · exact Or.inl (path_increasing hk e up)
    · have neq : (e zero).val≠(e one).val := fun eq=>by
        have h := congrArg Fin.val (e.injective (Fin.ext eq))
        change 0=1 at h; omega
      have rev : ((e.trans (pathReverse k)) zero).val<((e.trans (pathReverse k)) one).val := by
        change k-((e zero).val+1)<k-((e one).val+1)
        have := (e one).isLt
        have := (e zero).isLt
        omega
      have id := path_increasing hk (e.trans (pathReverse k)) rev
      right
      apply RelIso.ext
      intro i
      have eq : (e i).rev=i := DFunLike.congr_fun id i
      exact (Fin.rev_involutive (e i)).symm.trans (congrArg Fin.rev eq)
  have neq : (RelIso.refl _ : pathGraph k ≃g pathGraph k)≠pathReverse k := by
    intro h
    have e := congrArg Fin.val (DFunLike.congr_fun h zero)
    change 0=k-(0+1) at e
    omega
  let equiv : (pathGraph k ≃g pathGraph k) ≃ Bool := {
    toFun := fun e=>decide (e=pathReverse k)
    invFun := fun b=>if b then pathReverse k else RelIso.refl _
    left_inv := fun e=>by rcases classifies e with rfl|rfl <;> simp [neq]
    right_inv := fun b=>by cases b <;> simp [neq] }
  simpa only [aut,Fintype.card_bool] using Fintype.card_congr equiv

end
end EdgeInducibility
