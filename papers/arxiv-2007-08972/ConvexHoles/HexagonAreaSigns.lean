import ConvexHoles.SignatureRelabel

namespace ConvexHoles.Hexagon
open scoped Classical
noncomputable section

/-- The two equal-sign products in the planar determinant identity cannot
both have the sign opposite to the intervening product. -/
def AreaProductPattern (a b c d e f : Bool) : Prop :=
  ((a=b ∧ e=f) → c=d) ∧ ((a≠b ∧ e≠f) → c≠d)

private theorem same_product {a b : ℝ} (na : a≠0) (nb : b≠0) :
    0<a*b ↔ decide (0<a)=decide (0<b) := by
  rcases lt_or_gt_of_ne na with a₀|a₀ <;> rcases lt_or_gt_of_ne nb with b₀|b₀
  · simp [a₀.not_gt,b₀.not_gt,mul_pos_of_neg_of_neg a₀ b₀]
  · simp [a₀.not_gt,b₀,(mul_neg_of_neg_of_pos a₀ b₀).not_gt]
  · simp [a₀,b₀.not_gt,(mul_neg_of_pos_of_neg a₀ b₀).not_gt]
  · simp [a₀,b₀,mul_pos a₀ b₀]

/-- Grassmann–Plücker for the six triangle signs at one point. -/
theorem planar_area_pattern {o i j k l : Space 2}
    (p₁ : planarOrientation o i j≠0) (p₂ : planarOrientation o k l≠0)
    (p₃ : planarOrientation o i k≠0) (p₄ : planarOrientation o j l≠0)
    (p₅ : planarOrientation o i l≠0) (p₆ : planarOrientation o j k≠0) :
    AreaProductPattern (tripleSign o i j) (tripleSign o k l) (tripleSign o i k)
      (tripleSign o j l) (tripleSign o i l) (tripleSign o j k) := by
  have eq : planarOrientation o i j*planarOrientation o k l +
      planarOrientation o i l*planarOrientation o j k =
      planarOrientation o i k*planarOrientation o j l := by unfold planarOrientation; ring
  unfold AreaProductPattern tripleSign
  simp only [ne_eq,←same_product p₁ p₂,←same_product p₃ p₄,←same_product p₅ p₆]
  constructor
  · rintro ⟨x,y⟩; exact eq ▸ add_pos x y
  · rintro ⟨x,y⟩
    exact not_lt.mpr (eq ▸ add_nonpos (le_of_not_gt x) (le_of_not_gt y))

def RealSigns {n : ℕ} {V : Finset (Space 2)} (P : Fin n ↪ ↥V) (i j k : Fin n) :=
  tripleSign (P i).val (P j).val (P k).val

theorem increasing_area_pattern {n : ℕ} {V : Finset (Space 2)} (gp : GeneralPosition V)
    (P : Fin n ↪ ↥V) (o i j k l : Fin n) (diff : [o,i,j,k,l].Nodup) :
    let t := extendSigns (RealSigns P)
    AreaProductPattern (t o i j) (t o k l) (t o i k) (t o j l) (t o i l) (t o j k) := by
  dsimp only
  have e : extendSigns (RealSigns P)=RealSigns P := by
    funext a b c; exact extendSigns_sound V gp P a b c
  rw [e]
  have inj {a b : Fin n} (d : a≠b) : (P a).val≠(P b).val := fun h => d (P.injective (Subtype.ext h))
  have good (a b c : Fin n) (ab : a≠b) (ac : a≠c) (bc : b≠c) :=
    orientation_nonzero gp (P a).property (P b).property (P c).property (inj ab) (inj ac) (inj bc)
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_true,not_or] at diff
  apply planar_area_pattern <;> apply good <;> tauto

end
end ConvexHoles.Hexagon
