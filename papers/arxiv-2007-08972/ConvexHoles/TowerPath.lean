import ConvexHoles.BinaryTower
import ConvexHoles.TowerTrajectory

namespace ConvexHoles.Tower
set_option backward.isDefEq.respectTransparency false
open Polynomial
noncomputable section

def Level.nextBase {k : ℕ} (L : Level k) : L.carrier →+* L.next.carrier :=
  AdjoinRoot.of (stepPolynomial L.x)

def Level.nextRoot {k : ℕ} (L : Level k) : L.next.carrier :=
  AdjoinRoot.root (stepPolynomial L.x)

theorem adjoinRoot_tower_equation {K : Type} [Field K] (x : K) [Fact (Irreducible (stepPolynomial x))] :
    TowerStep (AdjoinRoot.of (stepPolynomial x) x) (AdjoinRoot.root (stepPolynomial x)) := by
  have rel := AdjoinRoot.eval₂_root (stepPolynomial x)
  simpa only [TowerStep,stepPolynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero,map_pow] using rel

theorem Level.next_equation {k : ℕ} (L : Level k) : TowerStep (L.nextBase L.x) L.nextRoot := by
  letI : Fact (Irreducible (stepPolynomial L.x)) := ⟨stepPolynomial_irreducible L.infinity L.simple⟩
  exact adjoinRoot_tower_equation L.x

theorem Level.next_coordinate {k : ℕ} (L : Level k) :
    L.next.x=L.nextRoot / L.nextBase L.x := rfl

private def extendPath {K F : Type*} [Field K] [Field F] {n : ℕ} (T : Trajectory K n)
    (E : K →+* F) (z : F) (rel : TowerStep (E (T.x n)) z) :
    Trajectory F (n+1) where
  x i := if i≤n then E (T.x i) else z / E (T.x n)
  z i := if i<n then E (T.z i) else z
  nonzero i hi := by
    by_cases h : i≤n
    · simpa [h] using E.injective.ne (T.nonzero i h)
    · have hn : E (T.x n)≠0 := by simpa using E.injective.ne (T.nonzero n le_rfl)
      have hz : z≠0 := by
        rintro rfl
        exact T.nonzero n le_rfl (by simpa [TowerStep] using rel.symm)
      simpa [h] using div_ne_zero hz hn
  step i hi := by
    by_cases h : i<n
    · simpa [h,h.le,TowerStep,map_pow,map_add] using congrArg E (T.step i h)
    · have eq : i=n := by omega
      subst i
      simpa using rel
  next i hi := by
    by_cases h : i<n
    · simpa [h,h.le,show i+1≤n by omega] using congrArg E (T.next i h)
    · have eq : i=n := by omega
      subst i
      simp

/-- Every earlier variable and Artin–Schreier root, transported to the
actual final function field by its tower embeddings. -/
def pathAt : (n : ℕ) → {T : Trajectory (level n).carrier n // T.x n=(level n).x}
  | 0 => ⟨{
      x := fun _ => base.x
      z := fun _ => 0
      nonzero := fun _ _ => RatFunc.X_ne_zero
      step := fun _ h => False.elim (Nat.not_lt_zero _ h)
      next := fun _ h => False.elim (Nat.not_lt_zero _ h) },rfl⟩
  | n+1 =>
    let old := pathAt n
    let L := level n
    let T := extendPath old.val L.nextBase L.nextRoot (old.property.symm ▸ L.next_equation)
    ⟨T,by
      change (extendPath old.val L.nextBase L.nextRoot _).x (n+1)=L.next.x
      simp [extendPath,old.property,L,Level.next_coordinate]⟩

theorem pathAt_next_old {n i : ℕ} (h : i≤n) :
    (pathAt (n+1)).val.x i=(level n).nextBase ((pathAt n).val.x i) := by simp [pathAt,extendPath,h]

theorem pathAt_next_root (n : ℕ) : (pathAt (n+1)).val.z n=(level n).nextRoot := by simp [pathAt,extendPath]

theorem pathAt_root_old {n i : ℕ} (h : i<n) :
    (pathAt (n+1)).val.z i=(level n).nextBase ((pathAt n).val.z i) := by simp [pathAt,extendPath,h]

end
end ConvexHoles.Tower
