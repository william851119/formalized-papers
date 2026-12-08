import KKEntropy.RainbowGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace KKEntropy.Rainbow
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nonredToBlue (C : Coloring V) (v x : V) :=
  (neighbors C 2 v).filter fun y => C {x,y}≠some 0

/-- Type A red edges form a triangle at both roots. Recording their green
and blue endpoints at v injects them into the admissible cross pairs. -/
theorem typeA_bound (C : Coloring V) (v : V) {x : V} (hx : x∈neighbors C 1 v) :
    (redEdgesAt C x∩redEdgesAt C v).card ≤
      ((neighbors C 1 v).card-1)*(nonredToBlue C v x).card := by
  let S := (neighbors C 1 v).erase x ×ˢ nonredToBlue C v x
  have into : redEdgesAt C x∩redEdgesAt C v⊆S.image (fun p : V×V => ({p.1,p.2}:Finset V)) := by
    intro e he
    obtain ⟨ex,ev⟩ := mem_inter.mp he
    obtain ⟨⟨u,y⟩,p,rfl⟩ := mem_image.mp ev
    obtain ⟨ug,yb⟩ := mem_product.mp (mem_filter.mp p).1
    have ux : u≠x := fun eq => red_avoids ex (eq ▸ mem_insert_self ..)
    have ycol := red_distinct_from_incident ex (mem_insert_of_mem (mem_singleton_self y))
    exact mem_image.mpr ⟨(u,y),mem_product.mpr ⟨mem_erase.mpr ⟨ux,ug⟩,mem_filter.mpr ⟨yb,ycol⟩⟩,rfl⟩
  have cap := (card_le_card into).trans card_image_le
  simpa [S,card_erase_of_mem hx] using cap

/-- Type B edges belong to the complement of the red edges forming triangles at v. -/
theorem typeB_bound (C : Coloring V) (v x : V) :
    (redEdgesAt C x\redEdgesAt C v).card≤(edges C 0).card-rooted C v := by
  rw [rooted,←card_sdiff_of_subset (red_at_sub C v)]
  exact card_le_card (sdiff_subset_sdiff_left _ (red_at_sub C x))

theorem all_nonred (C : Coloring V) (v : V) :
    (∑ x ∈ neighbors C 1 v, (nonredToBlue C v x).card) + rooted C v =
      (neighbors C 1 v).card*(neighbors C 2 v).card := by
  rw [rooted_eq_cross]
  let f := fun x => (neighbors C 2 v).filter (fun y => C {x,y}=some 0)
  have red : (redCross C v).card=∑ x∈neighbors C 1 v,(f x).card := by
    let S := redCross C v
    have one (x : V) (hx : x∈neighbors C 1 v) : (S.filter (fun p => p.1=x)).card=(f x).card := by
      refine card_bij' (fun p _ => p.2) (fun y _ => (x,y)) ?_ ?_ ?_ ?_
      · rintro ⟨a,b⟩ hp
        obtain ⟨hab,rfl⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hab).1).2,(mem_filter.mp hab).2⟩
      · intro y hy
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩,
          (mem_filter.mp hy).2⟩,rfl⟩
      · rintro ⟨a,b⟩ hp
        simp only [Prod.mk.injEq,and_true]
        exact (mem_filter.mp hp).2.symm
      · intros; rfl
    have total := sum_card_fiberwise_eq_card_filter S (neighbors C 1 v) Prod.fst
    have keep (p : V×V) (hp : p∈S) : p.1∈neighbors C 1 v := (mem_product.mp (mem_filter.mp hp).1).1
    rw [filter_true_of_mem keep] at total
    exact total.symm.trans (sum_congr rfl one)
  rw [red,←sum_add_distrib]
  apply sum_const_nat
  intro x _
  simpa [nonredToBlue,f] using card_filter_add_card_filter_not (s:=neighbors C 2 v) (fun y => C {x,y}≠some 0)

/-- The counting form of Claim 3.2, before division by the sampling denominators. -/
theorem claim3_2_count (C : Coloring V) (v : V) :
    rooted C v * ((neighbors C 1 v).card*rooted C v + ∑ x∈neighbors C 1 v, rooted C x) ≤
      (edges C 0).card*(neighbors C 1 v).card^2*(neighbors C 2 v).card := by
  let g := (neighbors C 1 v).card
  let b := (neighbors C 2 v).card
  let r := (edges C 0).card
  let q := rooted C v
  let s := ∑ x∈neighbors C 1 v,(nonredToBlue C v x).card
  have part := all_nonred C v
  change s+q=g*b at part
  have qr : q≤r := card_le_card (red_at_sub C v)
  have sum : (∑ x∈neighbors C 1 v, rooted C x)≤g*s+g*(r-q) := by
    dsimp [s]
    rw [mul_sum]
    rw [show g*(r-q)=∑ _x∈neighbors C 1 v,(r-q) by simp [g],←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have h := card_sdiff_add_card_inter (redEdgesAt C x) (redEdgesAt C v)
    have A := typeA_bound C v hx
    have B := typeB_bound C v x
    have weaken : (g-1)*(nonredToBlue C v x).card≤g*(nonredToBlue C v x).card :=
      Nat.mul_le_mul_right _ (Nat.sub_le ..)
    dsimp [rooted,g,r,q] at *
    omega
  change q*(g*q+_)≤r*g^2*b
  apply (Nat.mul_le_mul_left q (Nat.add_le_add_left sum (g*q))).trans
  have rq : r-q+q=r := Nat.sub_add_cancel qr
  calc
    q*(g*q+(g*s+g*(r-q))) ≤ q*(g*q+(g*s+g*(r-q)))+g*s*(r-q) := Nat.le_add_right _ _
    _ = (r-q+q)*g*(g*b) := by rw [←part]; ring
    _ = r*g^2*b := by rw [rq]; ring

end
end KKEntropy.Rainbow
