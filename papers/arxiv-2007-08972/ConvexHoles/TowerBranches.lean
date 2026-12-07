import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

namespace ConvexHoles.Tower
open Finset
noncomputable section
open scoped Classical

abbrev Constants := GaloisField 2 2
local instance : Fintype Constants := Fintype.ofFinite _

theorem card_constants : Fintype.card Constants = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  decide

theorem cube_unit (x : Constants) (hx : x≠0) : x^3=1 := by
  simpa [card_constants] using FiniteField.pow_card_sub_one_eq_one x hx

/-- The two possible z-residues above every nonzero x in the tower. -/
def roots : Finset Constants := (univ.erase 0).erase 1

theorem card_roots : roots.card=2 := by
  rw [roots,card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,card_constants]

theorem mem_roots {z : Constants} : z∈roots ↔ z≠1 ∧ z≠0 := by simp [roots]

theorem root_equation {z : Constants} (hz : z∈roots) : z^2+z=1 := by
  obtain ⟨one,zero⟩ := mem_roots.mp hz
  have prod : (z-1)*(z^2+z+1)=0 := by
    calc
      _ = z^3-1 := by ring
      _ = 0 := by rw [cube_unit z zero,sub_self]
  have h := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr one)
  calc
    z^2+z = (z^2+z+1)+1 := (CharTwo.add_cancel_right _ _).symm
    _ = 1 := by rw [h,zero_add]

theorem root_square_ne {z : Constants} (hz : z∈roots) : z^2≠z := by
  intro e
  have h := root_equation hz
  rw [e,CharTwo.add_self_eq_zero] at h
  exact zero_ne_one h

theorem root_square_mem {z : Constants} (hz : z∈roots) : z^2∈roots := by
  apply mem_roots.mpr
  obtain ⟨hne,hnz⟩ := mem_roots.mp hz
  refine ⟨?_,pow_ne_zero _ hnz⟩
  intro eq
  have h := root_equation hz
  rw [eq] at h
  exact hnz (add_eq_left.mp h)

/-- A split branch is specified by a nonzero first residue and one root
choice for every subsequent Artin–Schreier extension. -/
abbrev Branch (k : ℕ) := Constantsˣ × (Fin k → ↥roots)

theorem card_branches (k : ℕ) : Fintype.card (Branch k)=3*2^k := by
  simp [Branch,Fintype.card_units,card_constants,card_roots]

def branchFrobenius {k : ℕ} (b : Branch k) : Branch k :=
  (b.1^2, fun i => ⟨(b.2 i : Constants)^2,root_square_mem (b.2 i).property⟩)

theorem branchFrobenius_involutive (k : ℕ) :
    Function.Involutive (@branchFrobenius k) := by
  have fourth (x : Constants) : (x^2)^2=x := by
    rw [←pow_mul]
    simpa [card_constants] using FiniteField.pow_card x
  intro b
  apply Prod.ext
  · apply Units.ext
    exact fourth (b.1 : Constants)
  · funext i
    exact Subtype.ext (fourth (b.2 i))

theorem branchFrobenius_ne {k : ℕ} (b : Branch (k+1)) : branchFrobenius b≠b := by
  intro eq
  exact root_square_ne (b.2 0).property
    (congrArg (fun t : Branch (k+1) => (t.2 0 : Constants)) eq)

/-- Selecting one of the two first roots specifies one lift in each pair
of conjugate residue branches. -/
def chooseFirst {k : ℕ} (z : ↥roots) (b : Branch k) : Branch (k+1) :=
  (b.1, Fin.cons z b.2)

theorem chooseFirst_injective (k : ℕ) (z : ↥roots) : Function.Injective (@chooseFirst k z) := by
  intro b c eq
  apply Prod.ext
  · simpa [chooseFirst] using congrArg (fun t : Branch (k+1) => t.1) eq
  · funext i
    simpa [chooseFirst] using congrArg (fun t : Branch (k+1) => t.2 i.succ) eq

theorem chooseFirst_ne_conjugate {k : ℕ} (z : ↥roots) (b c : Branch k) :
    branchFrobenius (chooseFirst z b)≠chooseFirst z c := by
  intro eq
  apply root_square_ne z.property
  simpa [branchFrobenius,chooseFirst] using
    congrArg (fun t : Branch (k+1) => (t.2 0 : Constants)) eq

theorem roots_eq_pair (z : ↥roots) : roots={(z:Constants),(z:Constants)^2} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset z.property (singleton_subset_iff.mpr
    (root_square_mem z.property)))
  rw [card_roots]
  simp [(root_square_ne z.property).symm]

theorem chooseFirst_or_conjugate {k : ℕ} (z : ↥roots) (b : Branch (k+1)) :
    ∃ t : Branch k, b=chooseFirst z t ∨ b=branchFrobenius (chooseFirst z t) := by
  have fromFirst (a : Branch (k+1)) (eq : (a.2 0:Constants)=z) :
      a=chooseFirst z (a.1,Fin.tail a.2) := by
    apply Prod.ext
    · rfl
    · change a.2=Fin.cons z (Fin.tail a.2)
      rw [←(Subtype.ext eq : a.2 0=z),Fin.cons_self_tail]
  have mem := (roots_eq_pair z).le (b.2 0).property
  rw [mem_insert,mem_singleton] at mem
  rcases mem with h | h
  · exact ⟨_,Or.inl (fromFirst b h)⟩
  · have eq : ((branchFrobenius b).2 0:Constants)=z := by
      change (b.2 0:Constants)^2=z
      rw [h,←pow_mul]
      simpa [card_constants] using FiniteField.pow_card (z:Constants)
    have chosen := congrArg branchFrobenius (fromFirst _ eq)
    rw [branchFrobenius_involutive (k+1) b] at chosen
    exact ⟨_,Or.inr chosen⟩

def residue {k : ℕ} (b : Branch k) : (i : ℕ) → i≤k → Constantsˣ
  | 0, _ => b.1
  | i+1, h => Units.mk0 (b.2 ⟨i,h⟩ : Constants) (mem_roots.mp (b.2 ⟨i,h⟩).property).2 /
      residue b i (by omega)

theorem residue_equations {k i : ℕ} (b : Branch k) (hi : i<k) :
    let x : Constants := residue b i hi.le
    let z : Constants := b.2 ⟨i,hi⟩
    z^2+z=x^3 ∧ (residue b (i+1) hi : Constants)=z/x := by
  dsimp only
  constructor
  · rw [cube_unit _ (residue b i hi.le).ne_zero]
    exact root_equation (b.2 ⟨i,hi⟩).property
  · simp [residue]

end
end ConvexHoles.Tower
