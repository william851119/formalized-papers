import ConvexHoles.RunObstructions

namespace ConvexHoles.DoubleRun
open Finset
open scoped Classical
noncomputable section

/-- The geometric content of the eight-point comparison. The labels in order are
the center, its three sector rays, the far/near pair, and the next two points. -/
theorem turn_of_two_extensions {p : ℕ→Space 2} {V : Finset (Space 2)} (gp : GeneralPosition V)
    (inside : ∀i<8,p i∈V) (ordered : Set.InjOn (fun i=>p i 0) (Set.Iio 8))
    (horizontal : ∀i<4,∀j,4≤j → j<8 → p i 0<p j 0)
    (fm : p 0 0<p 2 0) (fv : p 0 0<p 3 0) (pair : p 5 0<p 4 0)
    (hi : 0<planarOrientation (p 0) (p 2) (p 1)) (lo : 0<planarOrientation (p 0) (p 3) (p 2))
    (p₁ : 0<planarOrientation (p 0) (p 2) (p 4)) (p₂ : 0<planarOrientation (p 0) (p 4) (p 1))
    (q₁ : 0<planarOrientation (p 0) (p 2) (p 5)) (q₂ : 0<planarOrientation (p 0) (p 5) (p 1))
    (r₁ : 0<planarOrientation (p 0) (p 3) (p 6)) (r₂ : 0<planarOrientation (p 0) (p 6) (p 2))
    (s₁ : 0<planarOrientation (p 0) (p 7) (p 3))
    (chord : ∀j,4≤j → j<8 → 0<planarOrientation (p 2) (p 3) (p j))
    (near₁ : 0<planarOrientation (p 2) (p 4) (p 5))
    (near₂ : 0<planarOrientation (p 4) (p 1) (p 5))
    (upper : ¬(IsHole ((range 7).image p) (({1,4,5,6}:Finset ℕ).image p) ∧
      ConvexPosition ((insert 7 ({1,4,5,6}:Finset ℕ)).image p)))
    (lower : ¬(IsHole ((range 7).image p) (({2,3,4,6}:Finset ℕ).image p) ∧
      ConvexPosition ((insert 7 ({2,3,4,6}:Finset ℕ)).image p))) :
    planarOrientation (p 5) (p 4) (p 6)<0 := by
  let F := frameOf gp inside ordered
  have turn {a b c : ℕ} (an : a<8) (bn : b<8) (cn : c<8) (ab : a≠b) (ac : a≠c) (bc : b≠c)
      (pos : 0<planarOrientation (p a) (p b) (p c)) : sortedTurn F.turn a b c=true := by
    change sortedTurn (rawTurn 8 p) a b c=true
    rw [sorted_turn_real gp inside ordered an.le bn.le cn.le ab ac bc]
    simpa [rawTurn,posSign,area,homogeneous,an.ne,bn.ne,cn.ne,det_affine] using pos
  have xdir {a b : ℕ} (an : a<8) (bn : b<8) (ab : a≠b) (lt : p a 0<p b 0) : sortedTurn F.turn 8 a b=true := by
    change sortedTurn (rawTurn 8 p) 8 a b=true
    rw [sorted_turn_real gp inside ordered le_rfl an.le bn.le an.ne.symm bn.ne.symm ab]
    simpa [rawTurn,posSign,area,homogeneous,an.ne,bn.ne,det_vertical] using lt
  have ne := area_ne gp inside ordered (a:=5) (b:=4) (c:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have nd : planarOrientation (p 5) (p 4) (p 6)≠0 := by simpa [area,homogeneous,det_affine] using ne
  by_contra! notneg
  apply first_conflict F
  all_goals first
    | apply xdir (by decide) (by decide) (by decide); first | assumption | exact horizontal _ (by decide) _ (by decide) (by decide)
    | apply turn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide); first | assumption | exact chord _ (by decide) (by decide) | exact notneg.lt_of_ne nd.symm
    | exact witnesses_of_no_extension gp inside ordered (by decide) (by decide) upper_captures upper
    | exact witnesses_of_no_extension gp inside ordered (by decide) (by decide) lower_captures lower

end
end ConvexHoles.DoubleRun
