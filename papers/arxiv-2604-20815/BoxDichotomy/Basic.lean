import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section

/-- Closed axis-parallel boxes, including boxes collapsed in any subset of the coordinates. -/
structure Box (D : Type*) where
  lo : D→ℝ
  hi : D→ℝ
  valid : ∀ j,lo j≤hi j

def Box.Contains {D : Type*} (b : Box D) (x : D→ℝ) := ∀ j,b.lo j≤x j ∧ x j≤b.hi j

def Box.directions {D : Type*} [Fintype D] (b : Box D) : Finset D := univ.filter fun j=>b.lo j<b.hi j

@[simp] theorem Box.mem_directions {D : Type*} [Fintype D] (b : Box D) (j : D) :
    j∈b.directions ↔ b.lo j<b.hi j := by simp [Box.directions]

/-- Each occurrence has its own label, so the same box can occur repeatedly in a part. -/
abbrev Family (D : Type*) {P : Type*} (V : P→Type*) := (i:P)→V i→Box D

variable {D P : Type*} {V : P→Type*}

def HasDirections [Fintype D] (B : Family D V) (F : P→Finset D) := ∀ i v,(B i v).directions=F i

def Edge (B : Family D V) (v : ∀ i,V i) := ∃ x,∀ i,(B i (v i)).Contains x

def Free (B : Family D V) (t : ℕ) := ¬∃ S : ∀i,Finset (V i),
    (∀i,(S i).card=t) ∧ ∀ v,(∀i,v i∈S i)→Edge B v

def edgeCount [Fintype P] [∀i,Fintype (V i)] (B : Family D V) : ℕ := (univ.filter (Edge B)).card

def TwoCoherent (F : P→Finset D) := ∃ (k : P) (a b : D),a≠b ∧ ∀ i,i≠k→a∈F i ∧ b∈F i

/-- The integral form of the paper's size function, also defined on empty subfamilies. -/
def g [Fintype P] (t : ℕ) (n : P→ℕ) := t*∑ i,∏ j∈univ.erase i,n j

variable [Fintype D] [Fintype P]

def attained (F : P→Finset D) (n : P→ℕ) (t : ℕ) : Set ℕ :=
  {m | ∃ B : Family D (fun i=>Fin (n i)), HasDirections B F ∧ Free B t ∧ edgeCount B=m}

def z (F : P→Finset D) (n : P→ℕ) (t : ℕ) := sSup (attained F n t)

omit [Fintype D] in
theorem edgeCount_le [∀i,Fintype (V i)] (B : Family D V) : edgeCount B≤∏i,Fintype.card (V i) := by
  change (univ.filter (Edge B)).card≤_
  simpa only [Fintype.card_pi] using card_le_univ (univ.filter (Edge B))

theorem attained_bdd (F : P→Finset D) (n : P→ℕ) (t : ℕ) : BddAbove (attained F n t) := by
  refine ⟨∏ i,n i,?_⟩
  rintro _ ⟨B,_,_,rfl⟩
  simpa only [Fintype.card_fin] using edgeCount_le B

theorem le_z {F : P→Finset D} {n : P→ℕ} {t : ℕ} (B : Family D (fun i=>Fin (n i)))
    (dir : HasDirections B F) (free : Free B t) : edgeCount B≤z F n t :=
  le_csSup (attained_bdd ..) (show edgeCount B∈attained F n t from ⟨B,dir,free,rfl⟩)

theorem z_le {F : P→Finset D} {n : P→ℕ} {t M : ℕ}
    (bound : ∀ B : Family D (fun i=>Fin (n i)),HasDirections B F→Free B t→edgeCount B≤M) :
    z F n t≤M := by
  apply csSup_le'
  rintro _ ⟨B,h,f,rfl⟩
  exact bound B h f

theorem g_const (t n : ℕ) : g (P:=P) t (fun _=>n)=t*Fintype.card P*n^(Fintype.card P-1) := by
  simp [g,card_erase_of_mem,mul_assoc]

end
end BoxDichotomy
