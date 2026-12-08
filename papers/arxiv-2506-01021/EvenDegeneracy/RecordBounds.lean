import EvenDegeneracy.QueryLaw
import EvenDegeneracy.Random.Failure

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω Z : Type*} [Fintype Ω]

/-- Represent an adaptive observation by its finite fiber. This also works when
the program appends its queries to a list of unbounded type. -/
def record (f : Ω → Z) (x : Ω) : Finset Ω := univ.filter (fun y => f y=f x)

theorem record_eq (f : Ω → Z) (x y : Ω) : record f x=record f y ↔ f x=f y := by
  constructor
  · intro h
    have hx : x∈record f y := h ▸ (show x∈record f x by simp [record])
    simpa [record] using hx
  · intro h
    simp [record,h]

/-- A nonempty observation cell that fixes E and F can be conditioned on
by first fixing E and then F. -/
theorem split_cell (P : Law Ω) (C E F : Ω → Prop) (h : ∀x,C x ↔ F x ∧ E x) (live : 0<prob P C) :
    ∃ e : 0<prob P E, ∃ f : 0<prob (condition P E e) F,
      condition P C live=condition (condition P E e) F f := by
  have e := live.trans_le (prob_mono P C E (fun x c => ((h x).mp c).2))
  have eq : (fun x => F x ∧ E x)=C := funext (fun x => propext (h x).symm)
  have pr : 0<prob (condition P E e) F := by rw [prob_condition,eq]; exact div_pos live e
  exact ⟨e,pr,((condition_twice P E F C h e pr).choose_spec).symm⟩

/-- Once an observation determines the initial revealed graph data, starting
from that data yields exactly the same law on a compatible observation cell. -/
theorem condition_refinement (P : Law Ω) (E F : Ω → Prop) (e : 0<prob P E)
    (f : 0<prob (condition P E e) F) (sub : ∀x,F x → E x) :
    ∃ live : 0<prob P F, condition (condition P E e) F f=condition P F live :=
  condition_twice P E F F (fun x => ⟨fun h => ⟨h,sub x h⟩,And.left⟩) e f

/-- Average a uniform conditional estimate over all possible observations
within a coarser event. Only compatible cells of positive mass matter. -/
theorem prob_by_records (P : Law Ω) (obs : Ω → Z) (C T : Ω → Prop) {b : ℝ} (hb : 0≤b)
    (fixed : ∀ x y,obs x=obs y → (C x ↔ C y))
    (bound : ∀ x,C x → ∀ pos : 0<prob P (fun y => obs y=obs x),
      prob (condition P (fun y => obs y=obs x) pos) T ≤ b) :
    prob P (fun x => C x ∧ T x) ≤ b*prob P C := by
  classical
  rw [prob_sum_fibers P (record obs),prob_sum_fibers P (record obs) C,mul_sum]
  apply sum_le_sum
  intro z _
  by_cases yes : ∃ x,record obs x=z ∧ C x
  · obtain ⟨x,rfl,c⟩ := yes
    have eq₁ : (fun y => record obs y=record obs x ∧ C y ∧ T y)=(fun y => T y ∧ obs y=obs x) := by
      funext y
      apply propext
      rw [record_eq]
      exact ⟨fun h => ⟨h.2.2,h.1⟩,fun h => ⟨h.2,(fixed y x h.2).mpr c,h.1⟩⟩
    have eq₂ : (fun y => record obs y=record obs x ∧ C y)=(fun y => obs y=obs x) := by
      funext y
      apply propext
      rw [record_eq]
      exact ⟨And.left,fun h => ⟨h,(fixed y x h).mpr c⟩⟩
    rw [eq₁,eq₂]
    rcases (prob_nonneg P (fun y => obs y=obs x)).eq_or_lt with dead|pos
    · rw [←dead,mul_zero]
      exact (prob_mono P _ _ (fun _ h => h.2)).trans_eq dead.symm
    · exact (div_le_iff₀ pos).mp (by simpa only [prob_condition] using bound x c pos)
  · have never (y) : ¬(record obs y=z ∧ C y ∧ T y) := fun h => yes ⟨y,h.1,h.2.1⟩
    have zero : prob P (fun y => record obs y=z ∧ C y ∧ T y)=0 := by simp [prob,never]
    rw [zero]
    exact mul_nonneg hb (prob_nonneg _ _)

end
end EvenDegeneracy.Random
