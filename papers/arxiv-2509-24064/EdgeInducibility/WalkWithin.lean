import EdgeInducibility.ClosedWalkReduction
import EdgeInducibility.LocalMatching

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
variable {V : Type*} (G : LocalGraph V)

/-- The reduced walk uses only original directed transitions, including their
endpoint signs, and has length at most the input length. -/
theorem reduce_given_walk {k : ℕ} (v : Fin (k+1)→V) (o a : Fin (k+1)→Bool)
    (edges : ∀i,0<G.mult (v i,o i) (v (i+1),a i)) (alt : ∀i,a i≠o (i+1)) :
    ∃ l≤k,∃ w : Fin (l+1)→V×Bool, Function.Injective w ∧
      (∀s,∃i,w s=(v i,o i) ∧ w (s+1)=(v (i+1),o (i+1))) ∧
      (∀s,G.Arc (w s) (w (s+1))) ∧ ∀u,(univ.filter fun s=>(w s).1=u).card≤2 := by
  let R (x y : V×Bool) := ∃i, x=(v i,o i) ∧ y=(v (i+1),o (i+1))
  have src : ∃ z : Fin (k+1)→V×Bool,∀i,R (z i) (z (i+1)) :=
    ⟨fun i=>(v i,o i),fun i=>⟨i,rfl,rfl⟩⟩
  have closed : DirectedClosed R := ⟨k,src⟩
  let l := Nat.find closed
  obtain ⟨q,walk⟩ := Nat.find_spec closed
  have ordered : ∀ {j},(∃s : Fin (j+1)→V×Bool,∀i,R (s i) (s (i+1)))→l≤j := fun h=>Nat.find_min' closed h
  let R' (x y : Fin (l+1)) := q x≠q y ∧ R (q x) (q y)
  have injective : Function.Injective q := by
    intro i j h
    by_contra ne
    have cut {s t : Fin (l+1)} (st : s<t) (eq : q s=q t) : False := by
      obtain ⟨len,smaller,h'⟩ := shorter_arc q walk st eq
      exact (not_lt_of_ge (ordered h')) smaller
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact cut lt h
    · exact cut lt h.symm
  refine ⟨l,ordered src,q,injective,walk,?_,?_⟩
  · intro s
    obtain ⟨i,eq,eq'⟩ := walk s
    rw [eq,eq']
    have arrow : a i=!(o (i+1)) := by
      have := alt i
      cases p : a i <;> cases z : o (i+1) <;> simp_all
    simpa only [Arc,doubleMultiplicity,←arrow] using edges i
  · intro u
    let S := univ.filter fun s=>(q s).1=u
    let sign (x : S) := (q x.val).2
    have inj : Function.Injective sign := by
      intro x y eq
      exact Subtype.ext (injective (Prod.ext ((mem_filter.mp x.prop).2.trans (mem_filter.mp y.prop).2.symm) eq))
    simpa only [S,Fintype.card_coe,Fintype.card_bool] using Fintype.card_le_of_injective sign inj
end EdgeInducibility.LocalGraph
