import BoxDichotomy.Basic

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section

/-- Observation 4.2. The point with coordinatewise maximum lower endpoints
lies in every one of the pairwise intersecting boxes. -/
theorem observation4_2 {D L : Type*} [Fintype L] [Nonempty L] (B : L→Box D)
    (pairs : ∀a b,a≠b→∃x,(B a).Contains x ∧ (B b).Contains x) :
    ∃x,∀i,(B i).Contains x := by
  let x (j : D) := univ.sup' univ_nonempty (fun i=>(B i).lo j)
  refine ⟨x,fun i j=>⟨le_sup' (fun a=>(B a).lo j) (mem_univ i),?_⟩⟩
  apply sup'_le
  intro a _
  by_cases eq : a=i
  · subst a; exact (B i).valid j
  · obtain ⟨w,h,k⟩ := pairs a i eq
    exact (h j).1.trans (k j).2
end
end BoxDichotomy
