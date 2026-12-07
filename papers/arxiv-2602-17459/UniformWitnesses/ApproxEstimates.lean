import UniformWitnesses.ApproxFibers
import UniformWitnesses.FiberCount

namespace UniformWitnesses
open Finset
noncomputable section
def starScale (d : ℕ) := 2^d*d.factorial
def pairScale (d : ℕ) := ∑ s ∈ range (d+1), 2^(d-2*s)*(d-2*s).factorial*(d.choose s)^2
def exceptionScale (d : ℕ) := 2+2*starScale d*pairScale d*(modelBound d+1)

namespace System
variable {V : Type*} [DecidableEq V] [Fintype V] {d s : ℕ} (M : System V d s)
local notation "n" => Fintype.card V

omit [Fintype V] in
theorem family_count : M.F.card ≤ M.F1.card+M.Flarge.card := by
  calc
    _ = (M.F1∪M.Flarge).card := congrArg Finset.card M.family_union
    _ ≤ _ := card_union_le ..

omit [DecidableEq V] in
theorem star_power (space : 2*(d+1)≤n) : n^d≤starScale d*(n-1).choose d :=
  SmallVC.pow_le_scaled_choose (t:=2) (by omega)

theorem claim2_8 {k : ℕ} (hs : 1≤s) (hd : 2*s≤d) (space : 2*(d+1)≤n)
    (near : (n-1).choose d≤M.F.card+k*n^(d-1))
    (small : 2*starScale d*(k+modelBound d)≤n) :
    n^s≤2*starScale d*M.B1.card := by
  let A := starScale d
  let B := modelBound d
  have large := M.claim2_6 (by omega) (by omega)
  have scaled := (star_power (V:=V) space).trans (Nat.mul_le_mul_left (starScale d) near)
  have split := M.family_count
  have sz : (n : ℕ)*n^(d-1)=n^d := by
    rw [← pow_succ',show d-1+1=d by omega]
  have two : 2*A*(k+B)*n^(d-1)≤n^d :=
    (Nat.mul_le_mul_right _ small).trans_eq sz
  have family : n^d≤A*(M.F1.card+(k+B)*n^(d-1)) := by
    apply scaled.trans
    apply Nat.mul_le_mul_left
    dsimp only [B]
    nlinarith only [large,split]
  have single : n^d≤2*A*M.F1.card := by nlinarith only [family,two]
  have fib : M.F1.card≤M.B1.card*n^(d-s) := M.singleton_union_count Subset.rfl (by omega)
  apply Nat.le_of_mul_le_mul_right (c:=n^(d-s)) _ (pow_pos (by omega) _)
  calc
    _ = n^d := by rw [←pow_add,show s+(d-s)=d by omega]
    _ ≤ 2*A*M.F1.card := single
    _ ≤ 2*A*(M.B1.card*n^(d-s)) := Nat.mul_le_mul_left _ fib
    _ = _ := by ring

theorem forbidden_upper {k : ℕ} (hs : 1≤s) (hd : 2*s≤d) (space : 2*(d+1)≤n)
    (near : (n-1).choose d≤M.F.card+k*n^(d-1)) :
    M.U.card≤(k+modelBound d+1)*n^(d-1) := by
  have pos : 0<n := by omega
  have de : 0<d := by omega
  have large := M.claim2_6 pos (by omega)
  have split := M.family_count
  have cap := M.corollary2_5
  have pascal : (n).choose d=(n-1).choose (d-1)+(n-1).choose d := by
    have c := Nat.choose_succ_succ (n-1) (d-1)
    rwa [show (n-1).succ=n by omega,show (d-1).succ=d by omega] at c
  have power : (n-1).choose (d-1) ≤ n^(d-1) :=
    (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  rw [pascal] at cap
  nlinarith only [large,split,near,cap,power]

theorem claim2_10 {k : ℕ} {x : V} (modal : M.Modal x) (hs : 1≤s) (hd : 2*s≤d)
    (space : 2*(d+1)≤n) (near : (n-1).choose d≤M.F.card+k*n^(d-1))
    (small : 2*starScale d*(k+modelBound d)≤n) :
    M.exceptions x ≤ exceptionScale d*(k+1)*n^(s-1) := by
  let l := 2*(n-1).choose (s-1)
  let m := M.exceptions x
  let A := 2*starScale d
  let T := pairScale d
  let B := modelBound d
  have b1 := M.claim2_8 hs hd space near small
  have inc := M.claim2_9 modal hs hd space
  have bound : 2^(d-2*s)*(d-2*s).factorial*(d.choose s)^2≤T :=
    single_le_sum (f:=fun t => 2^(d-2*t)*(d-2*t).factorial*(d.choose t)^2)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have rem := M.forbidden_upper hs hd space near
  have scale : (m-l)*n^(d-s)≤A*T*(k+B+1)*n^(d-1) := by
    calc
      _ = (m-l)*n^s*n^(d-2*s) := by
        rw [mul_assoc,←pow_add,show s+(d-2*s)=d-s by omega]
      _ ≤ (m-l)*(A*M.B1.card)*n^(d-2*s) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b1)
      _ = A*(M.B1.card*(m-l)*n^(d-2*s)) := by ring
      _ ≤ A*((2^(d-2*s)*(d-2*s).factorial*(d.choose s)^2)*M.U.card) :=
        Nat.mul_le_mul_left _ inc
      _ ≤ A*(T*((k+B+1)*n^(d-1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul bound rem)
      _ = _ := by ring
  have cut : m-l ≤ A*T*(k+B+1)*n^(s-1) := by
    apply Nat.le_of_mul_le_mul_right (c:=n^(d-s)) _ (pow_pos (by omega) _)
    convert scale using 1
    rw [mul_assoc,←pow_add,show s-1+(d-s)=d-1 by omega]
  have loose : l≤2*n^(s-1) := Nat.mul_le_mul_left _ ((Nat.choose_le_pow ..).trans
    (Nat.pow_le_pow_left (Nat.sub_le ..) _))
  have factor : k+B+1≤(B+1)*(k+1) := by nlinarith only [Nat.zero_le (B*k)]
  have fin : m≤(2+A*T*(k+B+1))*n^(s-1) := by
    rw [add_mul]
    omega
  exact fin.trans (Nat.mul_le_mul_right _ (calc
    _ ≤ 2+A*T*((B+1)*(k+1)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ factor) _
    _ ≤ exceptionScale d*(k+1) := by unfold exceptionScale; dsimp only [A,T,B]; nlinarith))

end System
end
end UniformWitnesses
