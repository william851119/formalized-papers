import ConvexHoles.HortonSelection
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ConvexHoles

def bitHeight (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, x => bitHeight w k x + if x.testBit k then w k else 0

@[simp] theorem bitHeight_zero (w : ℕ → ℝ) (x : ℕ) : bitHeight w 0 x=0 := rfl

theorem bitHeight_succ (w : ℕ → ℝ) (k x : ℕ) :
    bitHeight w (k+1) x=bitHeight w k x + if x.testBit k then w k else 0 := rfl

theorem bitHeight_split (w : ℕ → ℝ) (k l x : ℕ) :
    bitHeight w (k+l) x=bitHeight w k x+bitHeight (fun j => w (k+j)) l (x/2^k) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.add_succ,bitHeight_succ,ih,bitHeight_succ,Nat.testBit_div_two_pow,Nat.add_comm l k]
    abel

def prefixOffset (w : ℕ → ℝ) (m : ℕ) (p : Prefix) : ℝ :=
  bitHeight (fun j => w ((m-p.len)+j)) p.len p.addr.val

theorem bitHeight_child {w : ℕ → ℝ} {m : ℕ} {p : Prefix} {b : Bool} {x : BinaryWord m}
    (h : (p.child b).Matches x) :
    bitHeight w m x.val=bitHeight w (m-(p.len+1)) x.val+
      (if b then w (m-(p.len+1)) else 0)+prefixOffset w m p := by
  have parent : p.Matches x := by simpa using Prefix.matches_parent h
  obtain ⟨len, digit⟩ := h
  change p.len+1≤m at len
  change x.val/2^(m-(p.len+1))=2*p.addr.val+b.toNat at digit
  have eq := bitHeight_split w (m-p.len) p.len x.val
  rw [Nat.sub_add_cancel (by omega),parent.2] at eq
  rw [eq]
  unfold prefixOffset
  congr 1
  have k : m-p.len=(m-(p.len+1))+1 := by omega
  rw [k,bitHeight_succ]
  have bt : x.val.testBit (m-(p.len+1))=b := by
    rw [Nat.testBit_eq_decide_div_mod_eq,digit]
    cases b <;> simp [Nat.add_mod]
  rw [bt]

end ConvexHoles
