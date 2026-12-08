import ColorfulKK.Basic

namespace ColorfulKK
open Finset
open scoped Classical

/-- A finite projective plane of order q, with lines represented by their
point sets. Distinct points determine a line and distinct lines meet once. -/
structure ProjectiveIncidence (P : Type*) [Fintype P] (q : ℕ) where
  order_ge_two : 2≤q
  lines : Finset (Finset P)
  points : Fintype.card P=q^2+q+1
  size : ∀ l∈lines,l.card=q+1
  join : ∀ x y : P,x≠y→∃! l : Finset P,l∈lines ∧ x∈l ∧ y∈l
  meet : ∀ l∈lines,∀m∈lines,l≠m→(l∩m).card=1

end ColorfulKK
