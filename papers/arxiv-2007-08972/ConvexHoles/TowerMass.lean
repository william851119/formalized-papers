import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The finite fibers of a quadratic function-field extension; the ambient
set of places at a level can be infinite. -/
structure QuadraticPlaceTree (P : ℕ → Type*) where
  parent : (n : ℕ) → P (n+1) → P n
  fiber : (n : ℕ) → P n → Finset (P (n+1))
  mem_fiber : ∀ n p q, q ∈ fiber n p ↔ parent n q=p
  degree : (n : ℕ) → P n → ℕ
  ramification : (n : ℕ) → P (n+1) → ℕ
  inertia : (n : ℕ) → P (n+1) → ℕ
  degree_above : ∀ n p q, q∈fiber n p → degree (n+1) q=degree n p*inertia n q
  fundamental : ∀ n p, (∑ q ∈ fiber n p, ramification n q*inertia n q)=2

namespace QuadraticPlaceTree
variable {P : ℕ → Type*} (T : QuadraticPlaceTree P)

def aboveSet (n : ℕ) (S : Finset (P n)) := S.biUnion (T.fiber n)
def mass (n : ℕ) (S : Finset (P n)) := ∑ p ∈ S, T.degree n p

theorem weighted_fiber (n : ℕ) (p : P n) :
    (∑ q ∈ T.fiber n p, T.ramification n q*T.degree (n+1) q)=2*T.degree n p := by
  calc
    _ = ∑ q ∈ T.fiber n p, T.degree n p*(T.ramification n q*T.inertia n q) := by
      apply sum_congr rfl
      intro q hq
      rw [T.degree_above n p q hq]
      ac_rfl
    _ = _ := by rw [←mul_sum,T.fundamental,Nat.mul_comm]

theorem mass_above (n : ℕ) (S : Finset (P n)) {e : ℕ}
    (constant : ∀ p∈S, ∀ q∈T.fiber n p, T.ramification n q=e) :
    e*T.mass (n+1) (T.aboveSet n S)=2*T.mass n S := by
  have dis : (S : Set (P n)).PairwiseDisjoint (T.fiber n) := by
    intro p _ p' _ ne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact ne (((T.mem_fiber n p q).mp hq).symm.trans ((T.mem_fiber n p' q).mp hq'))
  rw [mass,aboveSet,sum_biUnion dis,mul_sum,mass,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum,←T.weighted_fiber n p]
  exact sum_congr rfl (fun q hq => by rw [constant p hp q hq])

/-- Two distinct children exhaust a degree-two place fiber. Both have
ramification and inertia degree one. -/
theorem two_children_exhaust (n : ℕ) (p : P n) {a b : P (n+1)}
    (ha : a∈T.fiber n p) (hb : b∈T.fiber n p) (ab : a≠b)
    (positive : ∀ q∈T.fiber n p, 0<T.ramification n q ∧ 0<T.inertia n q) :
    T.fiber n p={a,b} ∧ ∀ q∈T.fiber n p, T.ramification n q=1 ∧ T.inertia n q=1 := by
  have total := T.fundamental n p
  have weight (q : P (n+1)) (hq : q∈T.fiber n p) :
      1≤T.ramification n q*T.inertia n q := Nat.mul_pos (positive q hq).1 (positive q hq).2
  have size : (T.fiber n p).card ≤ 2 := by
    calc
      _ = ∑ _q ∈ T.fiber n p, 1 := by simp
      _ ≤ _ := sum_le_sum weight
      _ = 2 := total
  have sub : ({a,b} : Finset _)⊆T.fiber n p := by
    intro q hq
    rcases (show q=a ∨ q=b by simpa using hq) with rfl|rfl <;> assumption
  have card : ({a,b} : Finset _).card=2 := by simp [ab]
  have same := Finset.eq_of_subset_of_card_le sub (size.trans_eq card.symm)
  refine ⟨same.symm,?_⟩
  have wa := weight a ha
  have wb := weight b hb
  rw [←same,Finset.sum_pair ab] at total
  intro q hq
  rw [←same] at hq
  have h : T.ramification n q*T.inertia n q=1 := by
    rcases (show q=a ∨ q=b by simpa using hq) with rfl|rfl <;> omega
  exact (mul_eq_one_iff_of_one_le (positive q (same.symm ▸ hq)).1 (positive q (same.symm ▸ hq)).2).mp h

end QuadraticPlaceTree

/-- Classification data for the zero and infinity fibers. Index j denotes
the first escape from the zero branch into level j+1. The genus calculation
uses the local index of each child, never a count for the whole branch. -/
structure EscapeFamilies {P : ℕ → Type*} (T : QuadraticPlaceTree P) where
  infinity : (n : ℕ) → Finset (P n)
  escapes : (n j : ℕ) → Finset (P n)
  infinity_initial : ∃ p : P 1, infinity 1={p} ∧ T.degree 1 p=1
  infinity_above : ∀ n, 0<n → infinity (n+1)=T.aboveSet n (infinity n)
  infinity_ramified : ∀ n, 0<n → ∀ p∈infinity n, ∀ q∈T.fiber n p, T.ramification n q=2
  escape_initial : ∀ j, 0<j → ∃ p : P (j+1), escapes (j+1) j={p} ∧ T.degree (j+1) p=1
  escape_above : ∀ n j, 0<j → j+1≤n → escapes (n+1) j=T.aboveSet n (escapes n j)
  escape_index : ∀ n j, 0<j → j+1≤n → ∀ p∈escapes n j, ∀ q∈T.fiber n p,
    T.ramification n q=if n<2*j then 1 else 2
  separate : ∀ n i j, 0<i → i<j → j+1≤n → Disjoint (escapes n i) (escapes n j)
  separate_infinity : ∀ n j, 0<j → j+1≤n → Disjoint (infinity n) (escapes n j)

namespace EscapeFamilies
variable {P : ℕ → Type*} {T : QuadraticPlaceTree P} (E : EscapeFamilies T)

theorem infinity_mass (n : ℕ) (hn : 0<n) : T.mass n (E.infinity n)=1 := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨p,hp,deg⟩ := E.infinity_initial
    simp [hp,QuadraticPlaceTree.mass,deg]
  | succ n positive ih =>
    have eqn := T.mass_above n (E.infinity n) (E.infinity_ramified n positive)
    rw [←E.infinity_above n positive,ih] at eqn
    omega

theorem escape_mass (j t : ℕ) (hj : 0<j) :
    T.mass (j+1+t) (E.escapes (j+1+t) j)=2^(min t (j-1)) := by
  induction t with
  | zero =>
    obtain ⟨p,hp,deg⟩ := E.escape_initial j hj
    simp [hp,QuadraticPlaceTree.mass,deg]
  | succ t ih =>
    let n := j+1+t
    have hn : j+1≤n := by dsimp [n]; omega
    change T.mass (n+1) (E.escapes (n+1) j)=_
    have equation := T.mass_above n (E.escapes n j) (E.escape_index n j hj hn)
    rw [←E.escape_above n j hj hn] at equation
    change T.mass n (E.escapes n j)=_ at ih
    rw [ih] at equation
    by_cases phase : n<2*j
    · rw [if_pos phase,one_mul] at equation
      have a : t<j-1 := by dsimp [n] at phase; omega
      rw [min_eq_left (by omega : t+1≤j-1),pow_succ,equation,min_eq_left a.le,Nat.mul_comm]
    · rw [if_neg phase] at equation
      have a : j-1≤t := by dsimp [n] at phase; omega
      rw [min_eq_right a] at equation
      rw [min_eq_right (by omega : j-1≤t+1)]
      omega

/-- Actual support of the simple-pole classes in level n. -/
def simplePlaces (n : ℕ) : Finset (P n) :=
  E.infinity n ∪ (range (n/2)).biUnion (fun j => E.escapes n (j+1))

private theorem geometric_sum (m : ℕ) : 1+(∑ i ∈ range m, (2:ℕ)^i)=2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,←Nat.add_assoc,ih,pow_succ]
    omega

theorem simple_mass (n : ℕ) (hn : 0<n) : T.mass n (E.simplePlaces n)=2^(n/2) := by
  have fit {j} (hj : j∈range (n/2)) : j+1+1≤n := by
    have := mem_range.mp hj
    omega
  have dis : Disjoint (E.infinity n) ((range (n/2)).biUnion fun j => E.escapes n (j+1)) := by
    apply Finset.disjoint_left.mpr
    intro p pin groups
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp groups
    exact Finset.disjoint_left.mp (E.separate_infinity n (j+1) (by omega) (fit hj)) pin hp
  have pair : ((range (n/2) : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j => E.escapes n (j+1)) := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact E.separate n (i+1) (j+1) (by omega) (by omega) (fit hj)
    · exact (E.separate n (j+1) (i+1) (by omega) (by omega) (fit hi)).symm
  rw [QuadraticPlaceTree.mass,simplePlaces,sum_union dis,sum_biUnion pair]
  change T.mass n (E.infinity n)+(∑ j ∈ range (n/2),T.mass n (E.escapes n (j+1)))=_
  rw [E.infinity_mass n hn,←geometric_sum (n/2)]
  congr 1
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  have dim : j+1+1+(n-(j+1+1))=n := by omega
  have depth : j≤n-(j+1+1) := by omega
  apply (congrArg (fun l => T.mass l (E.escapes l (j+1))) dim.symm).trans
  simpa only [Nat.add_sub_cancel,min_eq_right depth] using
    E.escape_mass (j+1) (n-(j+1+1)) (by omega)

theorem simple_indices (n : ℕ) (hn : 0<n) (p : P n) (hp : p∈E.simplePlaces n)
    (q : P (n+1)) (hq : q∈T.fiber n p) : T.ramification n q=2 := by
  rcases mem_union.mp hp with hi|he
  · exact E.infinity_ramified n hn p hi q hq
  · obtain ⟨j,hj,ep⟩ := mem_biUnion.mp he
    have lt := mem_range.mp hj
    simpa only [if_neg (by omega : ¬n<2*(j+1))] using
      E.escape_index n (j+1) (by omega) (by omega) p ep q hq

/-- Compute the degree of the relative different from the actual exponents
of the places upstairs; all other places contribute zero. -/
theorem relative_different_degree (n : ℕ) (hn : 0<n) (d : P (n+1) → ℕ)
    (classify : ∀ q, d q=if T.parent n q∈E.simplePlaces n then 4 else 0)
    (S : Finset (P (n+1))) (covers : ∀ q, d q≠0 → q∈S) :
    (∑ q ∈ S, d q*T.degree (n+1) q)=4*2^(n/2) := by
  let above := T.aboveSet n (E.simplePlaces n)
  have mem {q : P (n+1)} : q∈above ↔ T.parent n q∈E.simplePlaces n := by
    constructor
    · intro h
      obtain ⟨p,hp,hq⟩ := mem_biUnion.mp h
      rwa [(T.mem_fiber n p q).mp hq]
    · intro h
      exact mem_biUnion.mpr ⟨_,h,(T.mem_fiber ..).mpr rfl⟩
  have sub : above⊆S := fun q h => covers q (by rw [classify,if_pos (mem.mp h)]; decide)
  have restrict : (∑ q ∈ above, d q*T.degree (n+1) q)=∑ q ∈ S, d q*T.degree (n+1) q := by
    apply sum_subset sub
    intro q _ no
    rw [classify,if_neg (fun h => no (mem.mpr h)),zero_mul]
  have mass := T.mass_above n (E.simplePlaces n) (E.simple_indices n hn)
  rw [E.simple_mass n hn] at mass
  change 2 * T.mass (n+1) above = _ at mass
  have equal : T.mass (n+1) above=2^(n/2) := by omega
  rw [←restrict,←equal,QuadraticPlaceTree.mass,mul_sum]
  exact sum_congr rfl (fun q hq => by rw [classify,if_pos (mem.mp hq)])

end EscapeFamilies
end
end ConvexHoles
