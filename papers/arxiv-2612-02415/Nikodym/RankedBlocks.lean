import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Ranked residue blocks used to realize the square-difference-free input of §3.1.
The argument follows Krachun, arXiv:2608.01325, Lemmas 3–5. -/

namespace Nikodym
namespace SquareFreeConstruction

/-- A modular square from one label to another strictly decreases the rank,
unless both labels coincide. The modulus is the square of q. -/
structure RankedBlock (q H : ℕ) (α : Type*) where
  pos : 0 < q
  val : α → Fin (q^2)
  height : α → Fin H
  descending : ∀ a b (z : ℕ), (val a).val + z^2 ≡ (val b).val [MOD q^2] →
    a = b ∨ (height b).val < (height a).val

namespace RankedBlock
variable {q H p J : ℕ} {α β : Type*}

theorem val_injective (A : RankedBlock q H α) : Function.Injective A.val := by
  intro a b eq
  by_contra neq
  have f := (A.descending a b 0 (by simp [eq,Nat.ModEq])).resolve_left neq
  have g := (A.descending b a 0 (by simp [eq,Nat.ModEq])).resolve_left (Ne.symm neq)
  omega

def reindex (A : RankedBlock q H α) (e : β ≃ α) : RankedBlock q H β where
  pos := A.pos
  val b := A.val (e b)
  height b := A.height (e b)
  descending a b z h := (A.descending (e a) (e b) z h).imp (fun eq ↦ e.injective eq) id

private theorem encode_lt {m n x y : ℕ} (hx : x < m) (hy : y < n) : m*y+x < m*n := by
  calc
    _ < m*y+m := Nat.add_lt_add_left hx _
    _ = m*(y+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hy

/-- Put the first block in the least significant positions. The rank reads the
two block heights in the reverse order of place values. -/
def append (A : RankedBlock q H α) (B : RankedBlock p J β) :
    RankedBlock (q*p) (H*J) (α × β) where
  pos := Nat.mul_pos A.pos B.pos
  val u := ⟨q^2*(B.val u.2).val + (A.val u.1).val,by
    rw [mul_pow]; exact encode_lt (A.val _).isLt (B.val _).isLt⟩
  height u := ⟨J*(A.height u.1).val + (B.height u.2).val,by
    rw [Nat.mul_comm H J]; exact encode_lt (B.height _).isLt (A.height _).isLt⟩
  descending := by
    rintro ⟨a,b⟩ ⟨c,d⟩ z hz
    change q^2*(B.val b).val + (A.val a).val + z^2 ≡ q^2*(B.val d).val + (A.val c).val [MOD (q*p)^2] at hz
    rw [mul_pow] at hz
    have hlow := hz.of_dvd (dvd_mul_right (q^2) (p^2))
    rw [Nat.add_assoc, Nat.modulus_mul_add_modEq_iff, Nat.modEq_modulus_mul_add_iff] at hlow
    rcases A.descending a c z hlow with rfl|smaller
    · have dv : q^2 ∣ z^2 := (Nat.left_modEq_add_iff.mp hlow.symm)
      obtain ⟨u,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dv
      have high : (B.val b).val + u^2 ≡ (B.val d).val [MOD p^2] := by
        apply Nat.ModEq.mul_left_cancel' (pow_ne_zero 2 A.pos.ne')
        apply Nat.ModEq.add_right_cancel' (A.val a).val
        convert hz using 1
        ring
      rcases B.descending b d u high with rfl|decr
      · exact Or.inl rfl
      · exact Or.inr (Nat.add_lt_add_left decr _)
    · right
      change J*(A.height c).val+(B.height d).val < J*(A.height a).val+(B.height b).val
      exact (encode_lt (B.height d).isLt smaller).trans_le (Nat.le_add_right ..)

/-- Combine coprime square moduli. Each component height is nonincreasing
along a square step, with at least one strict decrease on a nontrivial step. -/
def glue (A : RankedBlock q H α) (B : RankedBlock p J β) (co : q.Coprime p) :
    RankedBlock (q*p) (H+J) (α × β) where
  pos := Nat.mul_pos A.pos B.pos
  val u := ⟨Nat.chineseRemainder ((co.pow_left 2).pow_right 2) (A.val u.1) (B.val u.2),by
    rw [mul_pow]
    exact Nat.chineseRemainder_lt_mul _ _ _ (pow_ne_zero 2 A.pos.ne') (pow_ne_zero 2 B.pos.ne')⟩
  height u := ⟨(A.height u.1).val+(B.height u.2).val,Nat.add_lt_add (A.height _).isLt (B.height _).isLt⟩
  descending := by
    rintro ⟨a,b⟩ ⟨c,d⟩ z hz
    let g (s : α) (t : β) := Nat.chineseRemainder ((co.pow_left 2).pow_right 2) (A.val s) (B.val t)
    change (g a b).val + z^2 ≡ (g c d).val [MOD (q*p)^2] at hz
    rw [mul_pow] at hz
    have low := (((g a b).property.1.add_right (z^2)).symm.trans (hz.of_dvd (dvd_mul_right ..))).trans (g c d).property.1
    have high := (((g a b).property.2.add_right (z^2)).symm.trans (hz.of_dvd (dvd_mul_left ..))).trans (g c d).property.2
    rcases A.descending a c z low with rfl|lt <;> rcases B.descending b d z high with rfl|lt'
    · exact Or.inl rfl
    · exact Or.inr (Nat.add_lt_add_left lt' _)
    · exact Or.inr (Nat.add_lt_add_right lt _)
    · exact Or.inr (Nat.add_lt_add lt lt')

def unit : RankedBlock 1 1 (Fin 1) where
  pos := by decide
  val _ := 0
  height _ := 0
  descending _ _ _ _ := Or.inl (Subsingleton.elim ..)

def glueFin {c d : ℕ} (A : RankedBlock q H (Fin c)) (B : RankedBlock p J (Fin d)) (co : q.Coprime p) :
    RankedBlock (q*p) (H+J) (Fin (c*d)) := (A.glue B co).reindex finProdFinEquiv.symm

/-- Repeated blocks with a fixed square modulus. -/
def power {c : ℕ} (A : RankedBlock q H (Fin c)) (e : ℕ) : RankedBlock (q^e) (H^e) (Fin (c^e)) := by
  induction e with
  | zero => exact unit
  | succ e ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact (ih.append A).reindex finProdFinEquiv.symm

end RankedBlock
end SquareFreeConstruction
end Nikodym
