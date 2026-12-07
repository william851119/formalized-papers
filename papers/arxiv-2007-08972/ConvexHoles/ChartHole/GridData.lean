import ConvexHoles.ChartHole.Common

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

structure SplitData (n : ℕ) (L R : Finset (Space (n+1))) where
  ranges : Fin n → Finset ℝ
  three : ∀ j, ∃ a ∈ ranges j, ∃ b ∈ ranges j, ∃ c ∈ ranges j, a < b ∧ b < c
  Q : Finset (Space (n+1))
  c : ℝ
  H : ℝ
  t : ℝ
  gap_pos : 0 < t
  ok : GoodHeight Q Q (axis n) t
  grid : ∀ x : Space n, (∀ j, x j ∈ ranges j) → appendHeight x 0 ∈ Q ∧ appendHeight x H ∈ Q
  coord : ∀ x ∈ L ∪ R, ∀ j : Fin n, x j.castSucc ∈ ranges j
  lower : ∀ x ∈ L, c ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ c+H
  upper : ∀ x ∈ R, c+t ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ c+t+H

end
end ConvexHoles
