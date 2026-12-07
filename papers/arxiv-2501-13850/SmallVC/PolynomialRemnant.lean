import SmallVC.PolynomialCosts
import Mathlib.Combinatorics.SetFamily.Shadow

namespace SmallVC.Polynomial
open Finset FinsetFamily
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def setupCost (d n : ℕ) := ((d-3+1)*n^(d-3)*traceBound d)*((d+1)*n)
def roundCost (d n γ : ℕ) := (d+1)*n+(1+γ)*n^3

/-- Quantitative conclusions of the greedy run, before the last shadow estimate. -/
theorem remnant_bounds {F : Finset (Finset α)} {d : ℕ} (hd : 4≤d) (γ : ℕ)
    (uni : Uniform F (d+1)) (vc : F.vcDim≤d) (pos : 1≤Fintype.card α) :
    let n := Fintype.card α
    let t := n.choose d-F.card
    ∃ E : Finset (Finset α), ∃ D H : ℕ,
      Uniform E (d+1) ∧
      n.choose (d+1)≤E.card+setupCost d n+roundCost d n γ*t+F.card ∧
      (∂ E).card≤D+H ∧ H*γ≤n^(d-2)*traceBound d*(d+1) ∧
      D*(n-(d+1))≤(n.choose (d+1)-F.card)*(d+1) := by
  let n := Fintype.card α
  let t := n.choose d-F.card
  obtain ⟨B,largest⟩ := exists_witnesses uni vc
  have miss := fun A h => (largest A h).1
  let D := (topRows F B d).image B
  let H := heavyFaces F B d γ
  let U := initialPool F B d
  let C := layer α (d+1)\F
  let M := roundCost d n γ
  have used (A) (af : A∈F) (size : (B A).card=d) : B A∈D∪H :=
    mem_union_left _ (mem_image_of_mem B (mem_filter.mpr ⟨af,size⟩))
  have cost (Y) (yu : Y∈U) (Z) (zy : Z∈Y.powersetCard d) (ok : Z∉D∪H) :
      (U.filter (incompatible d F B Y Z)).card≤M :=
    selection_cost uni pos hd yu zy (fun q => ok (mem_union_right _ q))
  obtain ⟨s,Y,Z,E,adm,_,sub,halt,run⟩ := greedy_run (D∪H) U pool_subset used M cost U Subset.rfl
  have iter := claim_four_three uni B miss Y Z adm
  change F.card+s≤n.choose d at iter
  have lasts : s≤t := by dsimp [t]; omega
  have touched := initial_loss uni largest pos
  change (C\U).card≤setupCost d n at touched
  have rem : C.card = (C\U).card+U.card := (card_sdiff_add_card_eq_card pool_subset).symm
  have allsub : F⊆layer α (d+1) := fun A h => mem_layer.mpr (uni A h)
  have identity : C.card+F.card=n.choose (d+1) := by
    simpa only [layer_card] using card_sdiff_add_card_eq_card allsub
  have eu : Uniform E (d+1) := fun A h => pool_uniform A (sub h)
  have ban : ∂ E⊆D∪H := by
    intro A h
    obtain ⟨X,hx,ax,sz⟩ := mem_shadow_iff_exists_mem_card_add_one.mp h
    exact halt X hx (mem_powersetCard.mpr ⟨ax,by have := eu X hx; omega⟩)
  have boundH := heavy_count (B:=B) (γ:=γ) uni
  have countB := claim3_2_sizes uni largest (d-2)
  have cardD : D.card=(topRows F B d).card := card_image_of_injOn (witness_injective uni miss)
  refine ⟨E,D.card,H.card,eu,?_,(card_le_card ban).trans (card_union_le ..),?_,?_⟩
  · have rounds : s*M≤M*t := (Nat.mul_le_mul_right _ lasts).trans_eq (Nat.mul_comm ..)
    change n.choose (d+1)≤E.card+setupCost d n+M*t+F.card
    omega
  · exact boundH.trans (Nat.mul_le_mul_right _ (countB.trans
      (Nat.mul_le_mul_right (traceBound d) (Nat.choose_le_pow ..))))
  · rw [cardD]
    exact topRows_incidence uni miss

end
end SmallVC.Polynomial
