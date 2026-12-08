import KKEntropy.Induced
import Mathlib.Algebra.Polynomial.BigOperators
import KKEntropy.PartialShadow

namespace KKEntropy.Questions
open Polynomial Finset Higher.Induced
open scoped Classical Polynomial
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem vertex_split (e : V ↪ ℝ) {D I : Finset V} (sub : I⊆D) {v : V} (hv : v∈I) :
    point e (D.erase v) = point e (D\I) * point e (I.erase v) := by
  have eq : D.erase v=(D\I)∪(I.erase v) := by ext; grind
  rw [eq,point,prod_union (disjoint_left.mpr (by intro x hx hy; grind))]
  rfl

/-- All evaluation coordinates avoid the vertex labels and separate the finite
set of vertex polynomials. -/
structure EvaluationNodes (e : V ↪ ℝ) (d : ℕ) where
  node : Fin d → ℝ
  injective : Function.Injective node
  avoid : ∀ i v, node i≠e v
  separates : ∀ i,Function.Injective (fun D : Finset V => (point e D).eval (node i))

def evaluationNodes [Fintype V] (e : V ↪ ℝ) (d : ℕ) : EvaluationNodes e d := by
  classical
  let allPairs := (univ : Finset (Finset V × Finset V))
  let collision (p : Finset V × Finset V) := (point e p.1 - point e p.2).roots.toFinset
  let avoid := insert 0 (univ.image e ∪ allPairs.biUnion collision)
  let t := avoid.max' (insert_nonempty ..)
  let node (j : Fin d) : ℝ := t+1+j.val
  have big (j : Fin d) {x : ℝ} (hx : x∈avoid) : x<node j := by
    have h : x≤t := le_max' _ _ hx
    have nn : (0:ℝ)≤j.val := Nat.cast_nonneg _
    dsimp [node]; linarith
  refine ⟨node,fun i j h => Fin.ext (Nat.cast_injective (R:=ℝ) (add_left_cancel h)),?_,?_⟩
  · intro j v
    exact (big j (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)))).ne'
  · intro j D E eq
    by_contra ne
    have pn : point e D - point e E≠0 := sub_ne_zero.mpr ((point_injective e).ne ne)
    have hr : node j∈collision (D,E) := by
      exact Multiset.mem_toFinset.mpr ((mem_roots pn).mpr (by simpa [IsRoot.def,sub_eq_zero] using eq))
    exact (big j (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨(D,E),mem_univ _,hr⟩)))).false

end
end KKEntropy.Questions
