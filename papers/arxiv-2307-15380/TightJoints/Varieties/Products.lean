import TightJoints.Curves.PrincipalSymbol
import Mathlib.Data.List.FinRange

namespace TightJoints.Varieties
open Curves Module Finset
noncomputable section
variable {K : Type*} [Field K] {s d : ℕ}

/-- Isolate one factor in a mixed differential operator, retaining the
same complementary operator when that factor is replaced. -/
theorem factor_at (D : Fin s→End K (Ambient d K)) (r : Fin s→ℕ)
    (ord : ∀ i,D i∈operators d K (r i)) (i : Fin s) :
    ∃ R : End K (Ambient d K), R∈operators d K ((∑j,r j)-r i) ∧
      (List.ofFn D).prod=D i*R ∧ ∀ E∈operators d K (r i),
        (List.ofFn (Function.update D i E)).prod=E*R := by
  classical
  obtain ⟨u,v,split⟩ := List.append_of_mem (List.mem_finRange i)
  have good := List.nodup_finRange s
  rw [split,List.nodup_append] at good
  have left : i∉u := fun hu => good.2.2 i hu i List.mem_cons_self rfl
  have right := (List.nodup_cons.mp good.2.1).1
  let U := (u.map D).prod
  let V := (v.map D).prod
  have ordU := product_order D r ord u
  have ordV := product_order D r ord v
  have count : ∑j,r j=(u.map r).sum+r i+(v.map r).sum := by
    rw [←Fin.sum_ofFn, List.ofFn_eq_map,split]
    simp [add_assoc]
  refine ⟨U*V,?_,?_,?_⟩
  · rw [count,show (u.map r).sum+r i+(v.map r).sum-r i=(u.map r).sum+(v.map r).sum by omega]
    exact operators_mul ordU ordV
  · rw [List.ofFn_eq_map,split,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
    exact (operators_commute ordU (ord i)).left_comm _
  · intro E he
    let H := Function.update D i E
    have unchanged (w : List (Fin s)) (absent : i∉w) : w.map H=w.map D := by
      apply List.map_congr_left
      intro j hj
      have ne : j≠i := fun h => absent (h ▸ hj)
      exact Function.update_of_ne ne _ _
    change (List.ofFn H).prod=_
    rw [List.ofFn_eq_map,split,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
      unchanged u left,unchanged v right,show H i=E from Function.update_self ..]
    exact (operators_commute ordU he).left_comm _

end
end TightJoints.Varieties
