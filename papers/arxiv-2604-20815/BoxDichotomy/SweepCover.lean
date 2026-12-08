import BoxDichotomy.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section

/-- A block represents a consecutive region of vertical labels through a sequence
of endpoint events. A regular block keeps a common core during its lifetime. -/
structure Cover {n : ℕ} (A : ℕ→Finset (Fin n)) (T t : ℕ) where
  regular : Finset ℕ
  region : ℕ→Finset (Fin n)
  live : ℕ→Finset ℕ
  covers : ∀ k≤T,∀ v∈A k,∃ l∈live k,v∈region l
  disjoint : ∀ k≤T,∀ l∈live k,∀ m∈live k,l≠m→Disjoint (region l) (region m)
  convex : ∀ l,∀ {u v w},u∈region l→w∈region l→u≤v→v≤w→v∈region l
  size : ∀ k≤T,∀ l∈live k,((region l)∩A k).card≤5*t
  small_alone : ∀ k≤T,∀ l∈live k,l∉regular→live k={l}
  core : ∀ l∈regular,∃ S : Finset (Fin n),S.card=t ∧
    ∀ k≤T,l∈live k→S⊆region l∩A k
  budget : regular.card*t≤2*T

end
end BoxDichotomy.Sweep
