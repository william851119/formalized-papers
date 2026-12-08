import KKEntropy.Joints.Configuration
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace KKEntropy.Joints.Configuration
open Finset
open scoped Classical
noncomputable section
variable {F P L : Type*} [Field F] [Fintype P] [Fintype L] {d : ℕ} (C : Configuration F P L d)

/-- The d lines selected at p as part of the joints configuration. -/
def star (p : P) := univ.image (C.pick p)

/-- Incidences are the d marked incidences at each point, as in §3. -/
def linePoints (l : L) := univ.filter (fun p => l∈C.star p)

def linesOn (S : Finset P) : Finset L := S.biUnion C.star

/-- Every proper nonempty induced configuration has strictly smaller density. -/
def Critical : Prop := ∀ S : Finset P, S.Nonempty → S≠univ →
    S.card * Fintype.card L < (C.linesOn S).card * Fintype.card P

omit [Fintype P] [Fintype L] in
@[simp] theorem mem_star (p : P) (l : L) : l∈C.star p ↔ ∃ i,C.pick p i=l := by simp [star]

omit [Fintype L] in
@[simp] theorem mem_linePoints (l : L) (p : P) : p∈C.linePoints l ↔ l∈C.star p := by simp [linePoints]

omit [Fintype P] [Fintype L] in
@[simp] theorem mem_linesOn (S : Finset P) (l : L) :
    l∈C.linesOn S ↔ ∃ p∈S,l∈C.star p := by simp [linesOn,mem_biUnion]

omit [Fintype P] [Fintype L] in
@[simp] theorem card_star (p : P) : (C.star p).card=d := by
  rw [star,card_image_of_injective _ (C.pick_injective p)]
  simp

omit [Fintype L] in
theorem linePoints_nonempty_iff (l : L) : (C.linePoints l).Nonempty ↔ l∈C.linesOn univ := by
  simp [Finset.Nonempty,linesOn]

end
end KKEntropy.Joints.Configuration
