import Mathlib.Data.Nat.Basic

namespace ConvexHoles

private theorem edge_both (f : Bool → ℕ) (h : f false + f true = 2) (x : Bool) :
    f x + f (!x) = 2 := by
  cases x <;> simpa [Nat.add_comm] using h

private theorem face_both (f : Bool → Bool → ℕ)
    (h : f false false + f false true + f true false + f true true = 2) (x y : Bool) :
    f x y + f x (!y) + f (!x) y + f (!x) (!y) = 2 := by
  cases x <;> cases y <;> simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

/-- Fix one of the four tail bits of an exact five-dimensional net. Counts
of the other three bits in a half-bin sum to two on each edge. Counts in
either quarter of that half-bin sum to two on each face. These constraints
allow at most one point with any prescribed triple of bits in the quarter. -/
theorem quarterCube_le_one (h q : Bool × Bool × Bool → ℕ) (qh : ∀ v, q v ≤ h v)
    (ex : ∀ y z, h (false,y,z) + h (true,y,z) = 2)
    (ey : ∀ x z, h (x,false,z) + h (x,true,z) = 2)
    (ez : ∀ x y, h (x,y,false) + h (x,y,true) = 2)
    (fx : ∀ x, q (x,false,false) + q (x,false,true) + q (x,true,false) + q (x,true,true) = 2)
    (fy : ∀ y, q (false,y,false) + q (false,y,true) + q (true,y,false) + q (true,y,true) = 2)
    (fz : ∀ z, q (false,false,z) + q (false,true,z) + q (true,false,z) + q (true,true,z) = 2)
    (v : Bool × Bool × Bool) : q v ≤ 1 := by
  obtain ⟨x,y,z⟩ := v
  apply Nat.le_of_not_gt
  intro large
  have target := qh (x,y,z)
  have e₁ := edge_both (fun a => h (a,y,z)) (ex y z) x
  have e₂ := edge_both (fun b => h (!x,b,z)) (ey (!x) z) y
  have e₃ := edge_both (fun c => h (!x,!y,c)) (ez (!x) (!y)) z
  have q₁ := qh (!x,y,z)
  have q₃ := qh (!x,!y,!z)
  have f₁ := face_both (fun a c => q (a,y,c)) (fy y) x z
  have f₂ := face_both (fun a b => q (a,b,z)) (fz z) x y
  have f₃ := face_both (fun b c => q (!x,b,c)) (fx (!x)) y z
  omega

end ConvexHoles
