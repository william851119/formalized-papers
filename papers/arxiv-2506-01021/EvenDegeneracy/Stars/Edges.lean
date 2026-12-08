import EvenDegeneracy.Stars.Side

namespace EvenDegeneracy.Stars
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def lo (e : Pair V) : V := Sym2.lift ⟨min,min_comm⟩ e.val
def hi (e : Pair V) : V := Sym2.lift ⟨max,max_comm⟩ e.val

omit [Fintype V] in
theorem endpoints_lt (e : Pair V) : lo e < hi e := by
  obtain ⟨e,ne⟩ := e
  induction e using Sym2.inductionOn with
  | _ v u =>
    have h : v ≠ u := by simpa using ne
    change min v u < max v u
    rcases lt_or_gt_of_ne h with lt|lt <;> simp [lt.le,lt]

/-- The row of potential edges with center v and leaf condition R. -/
def row (v : V) (R : V → Prop) : Finset (Pair V) :=
  univ.filter fun e => (lo e=v ∧ R (hi e)) ∨ (hi e=v ∧ R (lo e))

def edges (R : V → V → Prop) : Finset (Pair V) := univ.filter fun e => R (lo e) (hi e)
def internal (S : Finset V) := edges fun v u => v∈S ∧ u∈S
def cross (A B : Finset V) := edges fun v u => (v∈A ∧ u∈B) ∨ (v∈B ∧ u∈A)
def forward (v : V) := row v (fun u => v<u)
def star (v : V) (S : Finset V) := row v (·∈S)

@[simp] theorem mem_row {v : V} {R : V→Prop} {e : Pair V} : e∈row v R ↔
    (lo e=v ∧ R (hi e)) ∨ (hi e=v ∧ R (lo e)) := by simp [row]

@[simp] theorem mem_edges {R : V→V→Prop} {e : Pair V} : e∈edges R ↔ R (lo e) (hi e) := by simp [edges]

theorem mem_forward {e : Pair V} {v : V} : e∈forward v ↔ lo e=v := by
  simp only [forward,mem_row]
  have := endpoints_lt e
  grind

theorem restrict_row {v : V} {R : V→Prop} {Q : V→V→Prop} (symm : ∀ a b, Q a b ↔ Q b a) :
    row v R ∩ edges Q = row v (fun u => R u ∧ Q v u) := by
  ext e
  simp only [mem_inter,mem_edges,mem_row]
  grind

theorem row_congr {v : V} {R S : V→Prop} (h : ∀u,R u ↔ S u) : row v R = row v S := by
  ext e
  simp only [mem_row,h]

def parity (X : Pair V → Bit) (A : Finset (Pair V)) := ∑e∈A,X e

omit [Fintype V] in
theorem parity_restrict (X : Pair V → Bit) (A S : Finset (Pair V)) :
    parity X A = parity X (A∩S) + parity X (A\S) := by
  simp only [parity]
  rw [←sum_union (disjoint_left.mpr (fun e h g => (mem_sdiff.mp g).2 (mem_inter.mp h).2))]
  congr 1
  ext e
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

omit [Fintype V] [LinearOrder V] in
theorem parity_of_agree {X Y : Pair V→Bit} {S A : Finset (Pair V)}
    (sub : A⊆S) (agree : ∀e∈S,X e=Y e) : parity X A=parity Y A :=
  sum_congr rfl (fun e h => agree e (sub h))

end
end EvenDegeneracy.Stars
