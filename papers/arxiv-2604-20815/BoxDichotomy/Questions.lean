import BoxDichotomy.Basic
import Mathlib.Analysis.Asymptotics.Defs

namespace BoxDichotomy
open Finset Filter Asymptotics
open scoped Classical

/-- Question 5.1 asks which rates describe the balanced extremal number
for a given 2-coherent direction vector. A candidate belongs to this set
when it has the same asymptotic order for fixed t. -/
def question5_1 {D P : Type*} [Fintype D] [Fintype P]
    (F : P→Finset D) (_coherent : TwoCoherent F) (t : ℕ) : Set (ℕ→ℝ) :=
  {rate | (fun n=>(z F (fun _=>n) t:ℝ)) =Θ[atTop] rate}

/-- Question 5.2. The first part varies in one coordinate and the second
in the other two coordinates of three-space. -/
def question5_2 (t : ℕ) : Set (ℕ→ℝ) :=
  let F : Bool→Finset (Fin 3) := fun i=>if i then {1,2} else {0}
  question5_1 F (by
    refine ⟨false,1,2,by decide,?_⟩
    rintro (_|_) h <;> simp_all [F]) t

/-- Question 5.3. The two directions of one part are complementary to the
two directions of the other in four-space. -/
def question5_3 (t : ℕ) : Set (ℕ→ℝ) :=
  let F : Bool→Finset (Fin 4) := fun i=>if i then {2,3} else {0,1}
  question5_1 F (by
    refine ⟨false,2,3,by decide,?_⟩
    rintro (_|_) h <;> simp_all [F]) t

end BoxDichotomy
