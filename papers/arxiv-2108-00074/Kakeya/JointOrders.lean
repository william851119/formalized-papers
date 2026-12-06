import Kakeya.PointConditions

namespace Kakeya
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

/-- The observation after Definition 8. The ceiling of (2−1/q)r is
2r−⌊r/q⌋, including when q does not divide r. -/
theorem vanishes_joint_orders {q : ℕ} (hq : 0<q) (r : ℕ)
    (a : Fin (n+1) → F) (b : Fin n → F) (t : F) (f : Poly (Fin (n+1)) F)
    (van : Vanishes (2*r-r/q) (linePoint a (Fin.cons 1 b) t) f) :
    VanishesAlong q r r a b t f := by
  have mono : Monotone (fun j : ℕ ↦ j-j/q) := by
    apply monotone_nat_of_le_succ
    intro j
    have h : (j+1)/q ≤ (j+q)/q := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hq] at h
    omega
  intro i hi
  have h := line_jet_dvd a (Fin.cons 1 b) t _ (hasse_vanishes _ (i.cons 0) _ f van)
  rw [degree_cons,zero_add] at h
  apply dvd_trans (pow_dvd_pow _ (show r-i.degree/q ≤ 2*r-r/q-i.degree from ?_)) h
  have := mono hi.le
  dsimp at this
  have := Nat.div_le_self i.degree q
  have := Nat.div_le_self r q
  omega

end
end Kakeya
