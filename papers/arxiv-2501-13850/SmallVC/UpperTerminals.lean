import SmallVC.UpperCycle
import Mathlib.Combinatorics.Pigeonhole

namespace SmallVC
open Finset Function
open scoped Classical
noncomputable section

/-- With no good cycle, follow each good vertex to the first vertex
outside G on its orbit. Every family member containing the starting
vertex contains this terminal vertex as well. -/
theorem terminal_map {n : ℕ} (F : Finset (Finset (Fin n))) (G : Finset (Fin n))
    (f : Fin n → Fin n) (closed : ∀ a∈G, ∀ X∈F, a∈X → f a∈X)
    (acyclic : ¬∃ a, ∃ k : ℕ, 0<k ∧ f^[k] a=a ∧ ∀ i<k, f^[i] a∈G) :
    ∃ b : Fin n → Fin n, (∀ a∈G, b a∉G) ∧ ∀ X∈F, ∀ a∈X, a∈G → b a∈X := by
  classical
  have escape (a : Fin n) : ∃ k : ℕ, f^[k] a∉G := by
    by_contra! good
    obtain ⟨i,j,lt,eq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
      (f:=fun i : ℕ => f^[i] a) (fun _ => Set.mem_univ _)
    apply acyclic
    refine ⟨f^[i] a,j-i,by omega,?_,?_⟩
    · rw [←Function.iterate_add_apply,show (j-i)+i=j by omega]
      exact eq.symm
    · intro k _
      rw [←Function.iterate_add_apply]
      exact good _
  let b (a) := f^[Nat.find (escape a)] a
  refine ⟨b,fun a _ => Nat.find_spec (escape a),?_⟩
  intro X xf a ax _
  have walk (i : ℕ) (le : i≤Nat.find (escape a)) : f^[i] a∈X := by
    induction i with
    | zero => exact ax
    | succ i ih =>
      have gi : f^[i] a∈G := not_not.mp (Nat.find_min (escape a) (by omega))
      rw [Function.iterate_succ_apply']
      exact closed _ gi X xf (ih (by omega))
  exact walk _ le_rfl

end
end SmallVC
