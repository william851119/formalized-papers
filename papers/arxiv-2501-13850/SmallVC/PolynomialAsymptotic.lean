import SmallVC.PolynomialRemnant

namespace SmallVC.Polynomial
open Finset

def chooseConstant (r : ℕ) := 2^r*r.factorial

theorem chooseConstant_pos (r : ℕ) : 0<chooseConstant r :=
  Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _)

/-- A polynomial lower bound for a binomial coefficient with fixed lower index. -/
theorem power_le_choose {n a r : ℕ} (large : 2*(r+a)≤n) :
    n^r ≤ chooseConstant r*(n-a).choose r := by
  have half : n≤2*(n-a+1-r) := by omega
  calc _ ≤ (2*(n-a+1-r))^r := Nat.pow_le_pow_left half r
       _ = 2^r*(n-a+1-r)^r := Nat.mul_pow ..
       _ ≤ 2^r*(n-a).descFactorial r := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
       _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; simp [chooseConstant,Nat.mul_assoc]

def lossConstant (d : ℕ) := (d-3+1)*traceBound d*(d+1)
def threshold (d : ℕ) := 4*chooseConstant (d-1)*(traceBound d*(d+1))
def polynomialConstant (d : ℕ) := 2*chooseConstant (d-1)*((d+1)+d*(d+2+threshold d))
def polynomialStart (d : ℕ) :=
  2*(d+3)+2*chooseConstant d+4*chooseConstant (d-1)*d*lossConstant d

theorem polynomialConstant_pos (d : ℕ) : 0<polynomialConstant d := by
  unfold polynomialConstant
  have := chooseConstant_pos (d-1)
  positivity

private theorem setup_eq {d n : ℕ} (hd : 4≤d) :
    setupCost d n=lossConstant d*n^(d-2) := by
  rw [show d-2=d-3+1 by omega,pow_succ]
  unfold setupCost lossConstant
  ring

private theorem round_le {n : ℕ} (d γ : ℕ) (pos : 1≤n) :
    roundCost d n γ≤(d+2+γ)*n^3 := by
  have cube : n≤n^3 := by simpa using (Nat.pow_le_pow_right pos (show 1≤3 by decide))
  calc _ ≤ (d+1)*n^3+(1+γ)*n^3 := Nat.add_le_add_right (Nat.mul_le_mul_left _ cube) _
       _ = _ := by ring

theorem layer_growth {d n : ℕ} (hd : 4≤d) (large : polynomialStart d≤n) :
    2*(n-1).choose (d-1) ≤ (n-2).choose d := by
  have bound := power_le_choose (n:=n) (r:=d) (a:=2) (by unfold polynomialStart at large; omega)
  have pow : n^d=n^(d-1)*n := by conv_lhs => rw [show d=d-1+1 by omega,pow_succ]
  have small : (n-1).choose (d-1)≤n^(d-1) := (Nat.choose_le_pow ..).trans
    (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have enough : 2*chooseConstant d≤n := by unfold polynomialStart at large; omega
  apply Nat.le_of_mul_le_mul_right (c:=chooseConstant d) _ (chooseConstant_pos d)
  calc _ ≤ (2*n^(d-1))*chooseConstant d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
       _ = n^(d-1)*(2*chooseConstant d) := by ring
       _ ≤ n^(d-1)*n := Nat.mul_le_mul_left _ enough
       _ ≤ (n-2).choose d*chooseConstant d := by rwa [←pow,Nat.mul_comm ((n-2).choose d)]

/-- Absorb the two error terms by first fixing Γ(d), then taking n large. -/
theorem absorb_errors {d n t H q : ℕ} (hd : 4≤d) (large : polynomialStart d≤n)
    (qle : q≤n) (heavy : H*threshold d≤n^(d-2)*traceBound d*(d+1))
    (lower : (n-1).choose (d-1) ≤
      d*setupCost d n+((d+1)+d*roundCost d n (threshold d))*t+H*q) :
    n^(d-4) ≤ polynomialConstant d*t := by
  let C := chooseConstant (d-1)
  let A := lossConstant d
  let R := d+2+threshold d
  let V := C*((d+1)+d*R)*t
  let key := traceBound d*(d+1)
  have keypos : 0<key := by dsimp [key,traceBound]; positivity
  have pos : 1≤n := by unfold polynomialStart at large; omega
  have power : n^(d-2)*n=n^(d-1) := by rw [←pow_succ,show d-2+1=d-1 by omega]
  have endPower : n^(d-4)*n^3=n^(d-1) := by rw [←pow_add,show d-4+3=d-1 by omega]
  have enough : 4*C*d*A≤n := by dsimp [C,A]; unfold polynomialStart at large; omega
  have cost1 : 4*(C*(d*setupCost d n)) ≤ n^(d-1) := by
    rw [setup_eq hd,←power]
    calc _ = n^(d-2)*(4*C*d*A) := by dsimp only [A]; ring
         _ ≤ _ := Nat.mul_le_mul_left _ enough
  have hbound : (4*C)*H≤n^(d-2) := by
    apply Nat.le_of_mul_le_mul_right (c:=key) _ keypos
    calc _ = H*threshold d := by dsimp [threshold,C,key]; ring
         _ ≤ _ := by simpa [key,Nat.mul_assoc] using heavy
  have cost2 : 4*(C*(H*q))≤n^(d-1) := by
    calc _ = (4*C*H)*q := by ring
         _ ≤ n^(d-2)*n := Nat.mul_le_mul hbound qle
         _ = _ := power
  have const1 : 1≤n^3 := Nat.one_le_pow _ _ pos
  have cost3 : C*(((d+1)+d*roundCost d n (threshold d))*t) ≤ V*n^3 := by
    have first : d+1≤(d+1)*n^3 := Nat.le_mul_of_pos_right _ const1
    have second := Nat.mul_le_mul_left d (round_le d (threshold d) pos)
    have sum := Nat.add_le_add first second
    calc _ ≤ C*(((d+1)*n^3 + d*(R*n^3))*t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ sum)
         _ = _ := by dsimp only [V]; ring
  have lowerBin : n^(d-1) ≤ C*(n-1).choose (d-1) :=
    power_le_choose (by unfold polynomialStart at large; omega)
  have combined := lowerBin.trans (Nat.mul_le_mul_left C lower)
  rw [Nat.mul_add,Nat.mul_add] at combined
  have main : n^(d-1)≤2*(V*n^3) := by omega
  apply Nat.le_of_mul_le_mul_right (c:=n^3) _ const1
  rw [endPower]
  exact main.trans_eq (by dsimp [V,R,C,polynomialConstant]; ring)

end SmallVC.Polynomial
