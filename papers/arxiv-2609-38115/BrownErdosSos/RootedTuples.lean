import BrownErdosSos.ColorPattern
import BrownErdosSos.SupportCount
import BrownErdosSos.RepeatedVertices

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {V : Type*} [Fintype V] {n r t : ℕ}

def roots (S : Seed V r t) (x : Finset (Fin n)) : Finset (V↪Fin n) :=
  univ.filter fun f=>x∈relabel f S.J

theorem root_inside (S : Seed V r t) (x : Finset (Fin n)) (f : roots S x) :
    x⊆supportOf f.val := by
  have mem := (mem_filter.mp f.prop).2
  obtain ⟨p,_,eq⟩ := mem_map.mp mem
  change p.map f.val=x at eq
  exact (congrArg (fun z=>z⊆supportOf f.val) eq).mp (map_subset_map.mpr (subset_univ _))

theorem shared_outside_root {x : Finset (Fin n)} (size : x.card=t)
    {f g : V↪Fin n} (meet : ¬Disjoint (rootResource f x t) (rootResource g x t)) :
    ∃v,v∈supportOf f\x ∧ v∈supportOf g\x := by
  obtain ⟨z,mem⟩ := not_disjoint_iff_nonempty_inter.mp meet
  obtain ⟨zf,zg⟩ := mem_inter.mp mem
  obtain ⟨ne,left⟩ := (mem_rootResource ..).mp zf
  have right := ((mem_rootResource ..).mp zg).2
  have outside : ¬z⊆x := fun sub=>ne (eq_of_subset_of_card_le sub (by omega))
  obtain ⟨v,vz,vx⟩ := not_subset.mp outside
  exact ⟨v,mem_sdiff.mpr ⟨left.1 vz,vx⟩,mem_sdiff.mpr ⟨right.1 vz,vx⟩⟩

theorem rooted_deficit (S : Seed V r t) (x : Finset (Fin n)) (size : x.card=t)
    (h : ℕ) (f : Fin (2*h) → roots S x)
    (partners : ∀i,∃j,j≠i ∧ ¬Disjoint (rootResource (f i).val x t) (rootResource (f j).val x t)) :
    (univ.biUnion (fun i=>supportOf (f i).val\x)).card+h≤2*h*(Fintype.card V-t) := by
  let B (i : Fin (2*h)) := supportOf (f i).val\x
  have sizes (i : Fin (2*h)) : (B i).card=Fintype.card V-t := by
    dsimp only [B]
    rw [card_sdiff_of_subset (root_inside S x (f i)),size]
    simp [supportOf]
  have shared (i : Fin (2*h)) : ∃v∈B i,2≤multiplicity B v := by
    obtain ⟨j,ne,meet⟩ := partners i
    obtain ⟨v,first,second⟩ := shared_outside_root size meet
    refine ⟨v,first,one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,first⟩,j,
      mem_filter.mpr ⟨mem_univ _,second⟩,ne.symm⟩⟩
  simpa using union_deficit B sizes (h:=h) (by simp) shared

def surviving (S : Seed V r t) (x : Finset (Fin n)) (h : ℕ) :=
  univ.filter fun f : Fin (2*h) → roots S x =>
    ∀i,∃j,j≠i ∧ ¬Disjoint (rootResource (f i).val x t) (rootResource (f j).val x t)

theorem surviving_count (S : Seed V r t) (x : Finset (Fin n)) (size : x.card=t)
    (h : ℕ) (k : ℕ) (keq : k=2*h*(Fintype.card V-t)-h) (fits : k≤n) :
    (surviving S x h).card≤n^k*(t+k)^(Fintype.card V*(2*h)) := by
  let F := smallSupport (I:=Fin (2*h)) (V:=V) x k
  let lift (f : surviving S x h) : F := ⟨fun i=>(f.val i).val,(mem_smallSupport ..).mpr (by
    have d := rooted_deficit S x size h f.val (mem_filter.mp f.prop).2
    rw [keq]
    exact Nat.le_sub_of_add_le d)⟩
  have inj : Function.Injective lift := by
    intro f g eq
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val eq) i)
  have le := Fintype.card_le_of_injective lift inj
  simp only [Fintype.card_coe] at le
  apply le.trans
  simpa only [F,size,Fintype.card_fin] using small_support_count (I:=Fin (2*h)) (V:=V) x fits

end
end BrownErdosSos.Packing
