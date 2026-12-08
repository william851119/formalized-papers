import EdgeInducibility.LocalGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Fin.Basic

namespace EdgeInducibility.LocalGraph
open Finset Relation
open scoped Classical
noncomputable section
variable {X V : Type*}

private theorem path_steps {R : X→X→Prop} {x y : X} (h : TransGen R x y) :
    ∃ n : ℕ, 0<n ∧ ∃ f : ℕ→X, f 0=x ∧ f n=y ∧ ∀ i<n,R (f i) (f (i+1)) := by
  induction h with
  | @single b h =>
    exact ⟨1,by decide,fun i=>if i=0 then x else b,by simp,by simp,by
      intro i hi
      have : i=0 := by omega
      simpa [this] using h⟩
  | @tail b c h last ih =>
    obtain ⟨n,hn,f,h0,he,steps⟩ := ih
    refine ⟨n+1,by omega,fun i=>if i≤n then f i else c,by simpa using h0,by simp,?_⟩
    intro i hi
    by_cases h : i=n
    · simpa [h,he,show ¬n+1≤n by omega] using last
    · have h1 : i<n := by omega
      simpa [h1.le,Nat.succ_le_of_lt h1] using steps i h1

private theorem closed_of_trans {R : X→X→Prop} {x : X} (h : TransGen R x x) :
    DirectedClosed R := by
  obtain ⟨_ | k,hn,f,h0,he,steps⟩ := path_steps h
  · omega
  refine ⟨k,fun i=>f i.val,?_⟩
  intro i
  change R (f i.val) (f (i+1).val)
  rw [Fin.val_add_one]
  split_ifs with last
  · subst i
    simpa only [Fin.val_last,he,h0] using steps k (by omega)
  · exact steps i.val i.isLt

/-- Order a finite type by a natural-valued key, breaking ties by a fixed enumeration. -/
def refineRank [Fintype X] (h : X→ℕ) : X ↪ ℕ where
  toFun x := (Fintype.card X+1)*h x+(Fintype.equivFin X x).val
  inj' := by
    intro x y eq
    have hx := (Fintype.equivFin X x).isLt
    have hy := (Fintype.equivFin X y).isLt
    apply (Fintype.equivFin X).injective
    apply Fin.ext
    have rem := congrArg (· % (Fintype.card X+1)) eq
    simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : (Fintype.equivFin X x).val < Fintype.card X+1),
      Nat.mod_eq_of_lt (by omega : (Fintype.equivFin X y).val < Fintype.card X+1)] using rem

theorem refineRank_lt [Fintype X] (h : X→ℕ) {x y : X} (lt : h x<h y) :
    refineRank h x<refineRank h y := by
  have hx := (Fintype.equivFin X x).isLt
  have mul := Nat.mul_le_mul_left (Fintype.card X+1) lt
  change (Fintype.card X+1)*h x+_ < (Fintype.card X+1)*h y+_
  rw [Nat.mul_succ] at mul
  omega

/-- Finite acyclic directed relations admit an injective topological numbering. -/
theorem exists_directed_order [Fintype X] {R : X→X→Prop} (acyclic : ¬DirectedClosed R) :
    ∃ rank : X ↪ ℕ, ∀ x y, R x y → rank x<rank y := by
  let before (x : X) := univ.filter fun z=>ReflTransGen R z x
  refine ⟨refineRank (fun x=>(before x).card),?_⟩
  intro x y xy
  apply refineRank_lt
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.tail xy⟩
  · intro eq
    have hy : y∈before y := mem_filter.mpr ⟨mem_univ _,.refl⟩
    rw [←eq] at hy
    exact acyclic (closed_of_trans (TransGen.trans_left (.single xy) (mem_filter.mp hy).2))

theorem no_cycle_of_order {R : X→X→Prop} (rank : X→ℕ)
    (up : ∀ x y,R x y → rank x<rank y) : ¬DirectedClosed R := by
  rintro ⟨k,v,walk⟩
  obtain ⟨i,_,maximum⟩ := exists_max_image univ (fun i=>rank (v i)) ⟨0,mem_univ _⟩
  exact (Nat.not_lt_of_ge (maximum (i+1) (mem_univ _))) (up _ _ (walk i))

variable {G : LocalGraph V}

/-- Proposition 4.8. Keep the earlier signed copy in a topological sort of the double cover. -/
theorem proposition4_8 [Fintype V] (acyclic : G.Acyclic) : Nonempty G.TopologicalOrder := by
  obtain ⟨rank,up⟩ := exists_directed_order (G.proposition4_6.mp acyclic)
  let sign (x : V) : Bool := decide (rank (x,true)<rank (x,false))
  have first (v : V) (s : Bool) : rank (v,sign v)≤rank (v,s) := by
    cases s <;> by_cases h : rank (v,true)<rank (v,false) <;> simp [sign,h] <;> omega
  let idx : V ↪ ℕ := ⟨fun v=>rank (v,sign v),fun a b e=>congrArg Prod.fst (rank.injective e)⟩
  refine ⟨⟨idx,sign,?_⟩⟩
  intro u v i j lt edge
  by_contra h
  have hi : (!i)=sign u := by
    cases i <;> cases h' : sign u <;> simp_all
  have arc : G.Arc (v,j) (u,!i) := by
    simpa only [Arc,doubleMultiplicity,Bool.not_not,G.symm (v,j) (u,i)] using edge
  have back := up _ _ arc
  rw [hi] at back
  have before := first v j
  change rank (u,sign u)<rank (v,sign v) at lt
  omega

theorem TopologicalOrder.acyclic [Fintype V] (O : G.TopologicalOrder) : G.Acyclic := by
  intro ⟨k,v,o,a,edges,alt⟩
  obtain ⟨i,_,first⟩ := exists_min_image univ (fun i=>O.rank (v i)) ⟨0,mem_univ _⟩
  let prev : Fin (k+1) := i-1
  have next : prev+1=i := by simpa only [prev] using sub_add_cancel i (1 : Fin (k+1))
  have diff (j : Fin (k+1)) : v j≠v (j+1) := by
    intro eq
    have bad := edges j
    rw [eq,G.loopless] at bad
    omega
  have nlt : O.rank (v i)<O.rank (v (i+1)) :=
    lt_of_le_of_ne (first _ (mem_univ _)) (fun h=>diff i (O.rank.injective h))
  have plt : O.rank (v i)<O.rank (v prev) := by
    apply lt_of_le_of_ne (first _ (mem_univ _))
    intro h
    exact diff prev (by rw [next]; exact (O.rank.injective h).symm)
  have out := O.signs _ _ _ _ nlt (edges i)
  have pre := edges prev
  rw [next,G.symm] at pre
  have incoming := O.signs _ _ _ _ plt pre
  exact alt prev (by rw [next,out,incoming])

end
end EdgeInducibility.LocalGraph
