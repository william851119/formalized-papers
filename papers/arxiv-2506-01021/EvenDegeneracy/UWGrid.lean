import EvenDegeneracy.Random.Stars
import Mathlib.Data.Nat.ModEq

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {s N Q : ℕ}

/-- A prefix has N actual auxiliary deletions and Q visits, with one extra visit allowed
for the odd round whose candidates are about to be tested. -/
structure Grid (V : Type*) (s N Q : ℕ) where
  W : Finset V
  reserve : Finset V
  reserve_sub : reserve⊆W
  block : V→ℕ
  reserved : ∀ v∈reserve,block v=0
  order : Fin N ↪ V
  inside : ∀i,order i∈W
  cycle : ∀i,block (order i)=i.val%s+1
  hs : 0<s
  visits_le : Q≤N+1

namespace Grid
variable (D : Grid V s N Q)

def time (x : V) := if h : ∃i,D.order i=x then (Classical.choose h).val else N
def alive (t : ℕ) := D.W.filter fun x=>t≤D.time x
def slice (t : ℕ) := D.W.filter fun x=>t≤D.time x ∧ D.time x<t+s

@[simp] theorem time_order (i : Fin N) : D.time (D.order i)=i.val := by
  unfold time
  split
  · rename_i h
    exact congrArg Fin.val (D.order.injective (Classical.choose_spec h))
  · rename_i h; exact (h ⟨i,rfl⟩).elim

theorem time_reserve {v : V} (h : v∈D.reserve) : D.time v=N := by
  unfold time
  split
  · rename_i hex
    obtain ⟨i,rfl⟩ := hex
    have eq := (D.reserved _ h).symm.trans (D.cycle i)
    omega
  · rfl

abbrev Key := {p : Fin Q × V // p.2∈D.W ∧ D.block p.2=p.1.val%s+1 ∧ p.1.val≤D.time p.2}

def start (k : D.Key) := k.val.1.val
def center (k : D.Key) := k.val.2
def Later (k : D.Key) := D.start k+s<Q ∧ D.start k+s≤D.time (D.center k)

def following (k : D.Key) (h : D.Later k) : D.Key :=
  ⟨(⟨D.start k+s,h.1⟩,D.center k),k.property.1,
    by simpa [start,center] using k.property.2.1,h.2⟩

def next (k : D.Key) : Option D.Key :=
  if h : D.Later k then some (D.following k h) else none

theorem center_not_reserve (k : D.Key) : D.center k∉D.reserve := by
  intro h
  have eq := (D.reserved _ h).symm.trans k.property.2.1
  omega

theorem slice_card (k : D.Key) (h : D.Later k) : (D.slice (D.start k)).card=s := by
  let image := (univ : Finset (Fin s)).image fun l=>D.order
    ⟨D.start k+l.val,by have := h.1; have := l.isLt; have := D.visits_le; omega⟩
  have eq : D.slice (D.start k)=image := by
    ext v
    constructor
    · intro hv
      obtain ⟨_,lo,hi⟩ := mem_filter.mp hv
      have lt : D.time v<N := by have := h.1; have := D.visits_le; omega
      have existsI : ∃i,D.order i=v := by
        by_contra ne
        simp [time,ne] at lt
      obtain ⟨i,rfl⟩ := existsI
      simp only [time_order] at lo hi
      refine mem_image.mpr ⟨⟨i.val-D.start k,by omega⟩,mem_univ _,?_⟩
      exact congrArg D.order (Fin.ext (by dsimp; omega))
    · intro hv
      obtain ⟨l,_,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨D.inside _,by simp [time_order]⟩
  rw [eq,show image.card=s from ?_]
  change ((univ : Finset (Fin s)).image _).card=s
  rw [card_image_of_injective]
  · simp
  · intro a b eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (D.order.injective eq)))

theorem spacing {a b : D.Key} (centers : D.center a=D.center b) (lt : D.start a<D.start b) :
    D.start a+s≤D.start b := by
  have eq : D.start a%s=D.start b%s := Nat.add_right_cancel
    ((a.property.2.1).symm.trans ((congrArg D.block centers).trans b.property.2.1))
  have congr : D.start a≡D.start a+(D.start b-D.start a) [MOD s] := by
    simpa [Nat.ModEq,Nat.add_sub_cancel' lt.le] using eq
  have dvd := Nat.left_modEq_add_iff.mp congr
  have le := Nat.le_of_dvd (show 0<D.start b-D.start a by omega) dvd
  omega

theorem key_eq {a b : D.Key} (centerEq : D.center a=D.center b)
    (startEq : D.start a=D.start b) : a=b :=
  Subtype.ext (Prod.ext (Fin.ext startEq) centerEq)

def original (k : D.Key) := star (D.center k) (D.alive (D.start k))
def difference (k : D.Key) := if D.Later k then star (D.center k) (D.slice (D.start k)) else D.original k
def cert (k : D.Key) := if D.Later k then D.difference k else star (D.center k) D.reserve

end Grid
end
end EvenDegeneracy.UW
