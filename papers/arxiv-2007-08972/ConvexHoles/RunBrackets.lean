import ConvexHoles.SignatureConvexity

namespace ConvexHoles.DoubleRun
open Finset
open scoped Classical
noncomputable section

/-- Determinant in homogeneous coordinates. The vertical direction at infinity
records the horizontal ordering of two affine points. -/
def det (a b c : Fin 3→ℝ) : ℝ :=
  a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

def affinePoint (a : Space 2) : Fin 3→ℝ := ![a 0,a 1,1]
def vertical : Fin 3→ℝ := ![0,1,0]

theorem det_affine (a b c : Space 2) :
    det (affinePoint a) (affinePoint b) (affinePoint c)=planarOrientation a b c := by
  change a 0*(b 1*1-1*c 1)-a 1*(b 0*1-1*c 0)+1*(b 0*c 1-b 1*c 0)=_
  unfold planarOrientation; ring

theorem det_vertical (a b : Space 2) : det vertical (affinePoint a) (affinePoint b)=b 0-a 0 := by
  change 0*(_-_)-1*(a 0*1-1*b 0)+0*(_-_)=_; ring

theorem det_cyclic (a b c : Fin 3→ℝ) : det a b c=det b c a := by unfold det; ring

theorem det_swap (a b c : Fin 3→ℝ) : det a c b= -det a b c := by unfold det; ring

def posSign (x : ℝ) : Bool := decide (0<x)

theorem sign_neg {x : ℝ} (nz : x≠0) : posSign (-x)= !(posSign x) := by
  rcases lt_or_gt_of_ne nz with h|h <;> simp [posSign,h,h.not_gt]

theorem sign_mul {x y : ℝ} (xn : x≠0) (yn : y≠0) :
    posSign (x*y)=(posSign x == posSign y) := by
  rcases lt_or_gt_of_ne xn with hx|hx <;> rcases lt_or_gt_of_ne yn with hy|hy <;>
    simp only [posSign] <;> simp [hx,hy,hx.not_gt,hy.not_gt,mul_pos_iff]

private theorem signs_mixed {x y z : ℝ} (xn : x≠0) (yn : y≠0) (zn : z≠0) (hs : x+y+z=0) :
    ¬(posSign x=posSign y ∧ posSign y=posSign z) := by
  rcases lt_or_gt_of_ne xn with hx|hx <;> rcases lt_or_gt_of_ne yn with hy|hy <;>
    rcases lt_or_gt_of_ne zn with hz|hz <;> first | linarith | simp [posSign,hx,hy,hz,hx.not_gt,hy.not_gt,hz.not_gt]

theorem det_rank_relation (p a b c d : Fin 3→ℝ)
    (h₁ : det p a b≠0) (h₂ : det p c d≠0) (h₃ : det p a c≠0)
    (h₄ : det p b d≠0) (h₅ : det p a d≠0) (h₆ : det p b c≠0) :
    ¬((posSign (det p a b)==posSign (det p c d))= !(posSign (det p a c)==posSign (det p b d)) ∧
      (!(posSign (det p a c)==posSign (det p b d)))=(posSign (det p a d)==posSign (det p b c))) := by
  have rel : det p a b*det p c d + -(det p a c*det p b d) + det p a d*det p b c=0 := by unfold det; ring
  simpa only [sign_neg (mul_ne_zero h₃ h₄),sign_mul h₁ h₂,sign_mul h₃ h₄,sign_mul h₅ h₆] using
    signs_mixed (mul_ne_zero h₁ h₂) (neg_ne_zero.mpr (mul_ne_zero h₃ h₄)) (mul_ne_zero h₅ h₆) rel

/-- For affine points the four signed complementary triangle areas add to zero. -/
theorem det_affine_relation (p q r s : Space 2)
    (a : planarOrientation q r s≠0) (b : planarOrientation p r s≠0)
    (c : planarOrientation p q s≠0) (d : planarOrientation p q r≠0) :
    ¬(posSign (planarOrientation q r s)= !(posSign (planarOrientation p r s)) ∧
      (!(posSign (planarOrientation p r s)))=posSign (planarOrientation p q s) ∧
      posSign (planarOrientation p q s)= !(posSign (planarOrientation p q r))) := by
  have rel : planarOrientation q r s-planarOrientation p r s+planarOrientation p q s-planarOrientation p q r=0 := by
    unfold planarOrientation; ring
  rcases lt_or_gt_of_ne a with ha|ha <;> rcases lt_or_gt_of_ne b with hb|hb <;>
    rcases lt_or_gt_of_ne c with hc|hc <;> rcases lt_or_gt_of_ne d with hd|hd <;>
    first | linarith | simp [posSign,ha,hb,hc,hd,ha.not_gt,hb.not_gt,hc.not_gt,hd.not_gt]

/-- Alternating extension of the table on increasing triples. -/
def sortedTurn (t : ℕ→ℕ→ℕ→Bool) (a b c : ℕ) : Bool :=
  if a<b then
    if b<c then t a b c else if a<c then !(t a c b) else t c a b
  else
    if a<c then !(t b a c) else if b<c then t b c a else !(t c b a)

def triangle (t : ℕ→ℕ→ℕ→Bool) (x a b c : ℕ) : Bool :=
  let T := sortedTurn t
  (T a b c == T a b x) && (T a b c == T b c x) && (T a b c == T c a x)

structure Frame (n : ℕ) where
  turn : ℕ→ℕ→ℕ→Bool
  rank : ∀p a b c d : ℕ, [p,a,b,c,d].Nodup → ([p,a,b,c,d].all (·≤n))=true →
    let T := sortedTurn turn
    ¬((T p a b == T p c d)= !(T p a c == T p b d) ∧
      (!(T p a c == T p b d))=(T p a d == T p b c))
  affine : ∀a b c d : ℕ, a<b → b<c → c<d → d<n →
    ¬(turn b c d= !(turn a c d) ∧ (!(turn a c d))=turn a b d ∧ turn a b d= !(turn a b c))

theorem force_true {b : Bool} (h : b=false → False) : b=true := by cases b <;> simp_all
theorem force_false {b : Bool} (h : b=true → False) : b=false := by cases b <;> simp_all

end
end ConvexHoles.DoubleRun
