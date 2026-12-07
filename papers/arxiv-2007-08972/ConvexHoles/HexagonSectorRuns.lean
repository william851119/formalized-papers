import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

variable {V : Type*} [DecidableEq V] {β : ℕ} [NeZero β]

/-- The outer vertices in t consecutive 3-sectors, starting at i and
wrapping around the inner polygon when necessary. -/
def sectorRun (S : Fin β → Finset V) (i : Fin β) (t : ℕ) : Finset V :=
  (range t).biUnion (fun k => S (i+(k : Fin β)))

private theorem inRun {S : Fin β → Finset V} {i : Fin β} {t : ℕ} {x : V} :
    x∈sectorRun S i t ↔ ∃k<t,x∈S (i+(k : Fin β)) := by simp [sectorRun]

theorem run_add (S : Fin β → Finset V) (i : Fin β) (r t : ℕ) :
    sectorRun S i (r+t)=sectorRun S i r ∪ sectorRun S (i+(r : Fin β)) t := by
  ext x
  simp only [mem_union,inRun]
  constructor
  · rintro ⟨k,hk,hx⟩
    by_cases kr : k<r
    · exact Or.inl ⟨k,kr,hx⟩
    · refine Or.inr ⟨k-r,by omega,?_⟩
      have split : r+(k-r)=k := by omega
      simpa only [add_assoc,←Nat.cast_add,split] using hx
  · rintro (⟨k,hk,hx⟩|⟨k,hk,hx⟩)
    · exact ⟨k,by omega,hx⟩
    · exact ⟨r+k,by omega,by simpa only [Nat.cast_add,add_assoc] using hx⟩

theorem run_one (S : Fin β → Finset V) (i : Fin β) : sectorRun S i 1=S i := by
  simp [sectorRun]

private theorem run_full (S : Fin β → Finset V) (i : Fin β) :
    sectorRun S i β=univ.biUnion S := by
  ext x
  rw [inRun,mem_biUnion]
  constructor
  · rintro ⟨k,hk,hx⟩
    exact ⟨_,mem_univ _,hx⟩
  · rintro ⟨j,_,hx⟩
    exact ⟨(j-i).val,(j-i).isLt,by simpa using hx⟩

/-- A vacant triangle gives a cut in the cyclic list. Each occupied
run following a vacancy of length t accounts for at most t+1 vertices. -/
theorem sector_count_of_vacancy (S : Fin β → Finset V) (occupied : Fin β → Prop)
    (vacant : ∀i,¬occupied i → S i=∅)
    (runs : ∀i t,t<β → (∀k<t,occupied (i+(k : Fin β))) → (sectorRun S i t).card≤t+1)
    (hole : ∃i,¬occupied i) : (univ.biUnion S).card≤β := by
  have cut (t : ℕ) (i : Fin β) (small : t≤β) (first : ¬occupied i) : (sectorRun S i t).card≤t := by
    induction t using Nat.strong_induction_on generalizing i with
    | h t ih =>
      cases t with
      | zero => simp [sectorRun]
      | succ t =>
        by_cases rest : ∀k<t,occupied ((i+1)+(k : Fin β))
        · rw [show t+1=1+t by omega,run_add,run_one,vacant i first,empty_union,Nat.cast_one]
          simpa only [Nat.add_comm t 1] using runs _ t (by omega) rest
        · push_neg at rest
          obtain ⟨k,kt,empty⟩ := rest
          have split : t+1=(k+1)+(t-k) := by omega
          rw [split,run_add]
          apply (card_union_le ..).trans
          have l := ih (k+1) (by omega) i (by omega) first
          have r := ih (t-k) (by omega) (i+((k+1 : ℕ) : Fin β)) (by omega)
            (by simpa [Nat.cast_add,add_assoc,add_comm,add_left_comm] using empty)
          omega
  obtain ⟨i,missing⟩ := hole
  simpa [run_full] using cut β i le_rfl missing

/-- Removing one sector leaves outer vertices in no more than β places:
the other β−1 sectors form a single cyclic run. -/
theorem remaining_sector_bound (S : Fin β → Finset V) (i : Fin β)
    (runs : ∀j t,t<β → (sectorRun S j t).card≤t+1) :
    ((univ.erase i).biUnion S).card≤β := by
  have bpos : 0<β := Nat.pos_of_ne_zero (NeZero.ne β)
  apply (card_le_card (t:=sectorRun S (i+1) (β-1)) ?_).trans
  · have cap := runs (i+1) (β-1) (by omega)
    omega
  · intro x hx
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    have ne := (mem_erase.mp hj).1
    let k := (j-i).val
    have klt : k<β := (j-i).isLt
    have kp : 0<k := by
      by_contra! zero
      have eq : j-i=0 := Fin.ext (Nat.eq_zero_of_le_zero zero)
      exact ne (sub_eq_zero.mp eq)
    apply inRun.mpr
    refine ⟨k-1,by omega,?_⟩
    have split : 1+(k-1)=k := by omega
    have sum : i+1+((k-1 : ℕ) : Fin β)=j := by
      rw [add_assoc,←Nat.cast_one (R:=Fin β),←Nat.cast_add,split]
      simp [k]
    simpa [sum] using xj

end
end ConvexHoles.Hexagon
