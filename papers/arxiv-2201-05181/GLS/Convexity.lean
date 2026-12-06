import Mathlib.Data.Nat.Choose.Basic

namespace GLS

/-- The convexity of the sequence of binomial coefficients in its upper index. -/
theorem choose_transfer (t x y c : ℕ) (hxy : x≤y) :
    (x+c).choose t + y.choose t ≤ x.choose t + (y+c).choose t := by
  cases t with
  | zero => simp
  | succ t =>
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.add_succ x c,Nat.add_succ y c,Nat.choose_succ_succ (x+c) t,Nat.choose_succ_succ (y+c) t]
      have := Nat.choose_le_choose t (Nat.add_le_add_right hxy c)
      simp only [Nat.succ_eq_add_one] at *
      omega

theorem choose_pair_bound (t x a b y : ℕ) (hxa : x≤a) (hxb : x≤b) (sum : a+b=x+y) :
    a.choose t + b.choose t ≤ x.choose t + y.choose t := by
  have ax : x+(a-x)=a := by omega
  have byx : b+(a-x)=y := by omega
  simpa only [ax,byx] using choose_transfer t x b (a-x) hxb

theorem choose_without_carry (t b c : ℕ) (ht : 0<t) (hc : c≤b) :
    c.choose t + (b-c).choose t ≤ b.choose t := by
  have h := choose_pair_bound t 0 c (b-c) b (by omega) (by omega) (by omega)
  simpa [Nat.choose_eq_zero_of_lt ht] using h

theorem choose_with_carry (t d b c : ℕ) (hbc : b<c) (hc : c≤d) :
    c.choose t + (b+d-c).choose t ≤ d.choose t + b.choose t := by
  simpa only [Nat.add_comm (b.choose t)] using
    choose_pair_bound t b c (b+d-c) d (by omega) (by omega) (by omega)

def extremalCount (d t n : ℕ) := n/d*d.choose t+(n%d).choose t

theorem extremalCount_parts (d t a b : ℕ) (hd : 0<d) (hb : b<d) :
    extremalCount d t (a*d+b) = a*d.choose t + b.choose t := by
  have div : (a*d+b)/d=a := by rw [Nat.mul_comm a d,Nat.mul_add_div hd,Nat.div_eq_of_lt hb,Nat.add_zero]
  simp [extremalCount,div,Nat.mod_eq_of_lt hb]

/-- Both remainder cases in the deletion recurrence, including a carry into the next block. -/
theorem extremalCount_add_piece (d t n c : ℕ) (hd : 0<d) (ht : 0<t) (hc : c≤d) :
    extremalCount d t n + c.choose t ≤ extremalCount d t (n+c) := by
  let a:=n/d
  let b:=n%d
  have hb : b<d := Nat.mod_lt _ hd
  have split : a*d+b=n := by dsimp [a,b]; rw [Nat.mul_comm,Nat.div_add_mod]
  have base : extremalCount d t n=a*d.choose t+b.choose t := rfl
  rw [base]
  by_cases h : b+c<d
  · have eq : n+c=a*d+(b+c) := by omega
    rw [eq,extremalCount_parts _ _ _ _ hd h]
    have conv := choose_pair_bound t 0 b c (b+c) (by omega) (by omega) (by omega)
    have z := Nat.choose_eq_zero_of_lt ht
    omega
  · let x:=b+c-d
    have hx : x<d := by dsimp [x]; omega
    have eq : n+c=(a+1)*d+x := by rw [Nat.add_mul]; dsimp [x]; omega
    rw [eq,extremalCount_parts _ _ _ _ hd hx,Nat.add_mul,Nat.one_mul]
    have conv := choose_pair_bound t x b c d (by dsimp [x]; omega) (by dsimp [x]; omega) (by dsimp [x]; omega)
    omega

end GLS
