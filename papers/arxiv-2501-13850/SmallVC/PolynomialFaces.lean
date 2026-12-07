import SmallVC.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

namespace SmallVC.Polynomial
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

def layer (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) : Finset (Finset α) := univ.powersetCard d
@[simp] theorem mem_layer {A : Finset α} {d : ℕ} : A∈layer α d ↔ A.card=d := by simp [layer]
@[simp] theorem layer_card (d : ℕ) : (layer α d).card=(Fintype.card α).choose d := by simp [layer]

def topRows (F : Finset (Finset α)) (B : Finset α → Finset α) (d : ℕ) :=
  F.filter (fun A => (B A).card=d)

theorem fiber_bottom {F : Finset (Finset α)} {B : Finset α→Finset α}
    {d : ℕ} (uni : Uniform F (d+1)) (miss : ∀ A∈F, Missing F A (B A))
    {A : Finset α} (ha : A∈topRows F B d) :
    Fintype.card α-(d+1) ≤
        ((layer α (d+1)\F).bipartiteAbove (fun X Y => B X⊆Y) A).card := by
  obtain ⟨inF,sz⟩ := mem_filter.mp ha
  have witness := miss A inF
  have outside : ((univ : Finset α)\A).card=Fintype.card α-(d+1) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,uni A inF]
  rw [←outside]
  apply card_le_card_of_injOn (fun x => insert x (B A))
  · intro x hx
    have out := (mem_sdiff.mp hx).2
    have fresh : x∉B A := fun h => out (witness.1 h)
    have notF : insert x (B A)∉F := by
      intro h
      have eq := witness.unique_superset uni inF h sz (subset_insert ..)
      exact out (eq ▸ mem_insert_self ..)
    exact mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_layer.mpr (by rw [card_insert_of_notMem fresh,sz]),notF⟩,subset_insert ..⟩
  · intro x hx y _ eq
    change insert x (B A) = insert y (B A) at eq
    have m : x∈insert y (B A) := eq ▸ (mem_insert_self x (B A))
    exact (mem_insert.mp m).resolve_right (fun h => (mem_sdiff.mp hx).2 (witness.1 h))

omit [Fintype α] in
theorem witness_injective {F : Finset (Finset α)} {B : Finset α→Finset α}
    {d : ℕ} (uni : Uniform F (d+1)) (miss : ∀ A∈F, Missing F A (B A)) :
    Set.InjOn B (topRows F B d : Set (Finset α)) := by
  intro A ha X hx eq
  obtain ⟨af,sz⟩ := mem_filter.mp ha
  obtain ⟨xf,_⟩ := mem_filter.mp hx
  exact (miss A af).unique_superset uni af xf sz (eq ▸ (miss X xf).1)

omit [Fintype α] in
theorem fiber_top_image {F : Finset (Finset α)} {B : Finset α→Finset α}
    {d : ℕ} (Y : Finset α) :
    ((topRows F B d).bipartiteBelow (fun X Y => B X⊆Y) Y).image B ⊆ Y.powersetCard d := by
  intro Z hz
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨row,sub⟩ := mem_filter.mp ha
  exact mem_powersetCard.mpr ⟨sub,(mem_filter.mp row).2⟩

omit [Fintype α] in
theorem fiber_top {F : Finset (Finset α)} {B : Finset α→Finset α}
    {d : ℕ} (uni : Uniform F (d+1)) (miss : ∀ A∈F, Missing F A (B A))
    {Y : Finset α} (size : Y.card=d+1) :
    ((topRows F B d).bipartiteBelow (fun X Y => B X⊆Y) Y).card ≤ d+1 := by
  have cap := card_le_card (fiber_top_image (F:=F) (B:=B) (d:=d) Y)
  have inj : Set.InjOn B (((topRows F B d).bipartiteBelow (fun X Y => B X⊆Y) Y) : Set _) :=
    (witness_injective uni miss).mono fun _ h => (mem_filter.mp h).1
  rw [card_image_of_injOn inj,
    card_powersetCard,size,Nat.choose_succ_self_right] at cap
  exact cap

/-- Equation (4) before division. Every full-size missing trace supplies
n−d−1 absent cofaces, and an absent coface contains at most d+1 traces. -/
theorem topRows_incidence {F : Finset (Finset α)} {B : Finset α→Finset α}
    {d : ℕ} (uni : Uniform F (d+1)) (miss : ∀ A∈F, Missing F A (B A)) :
    (topRows F B d).card * (Fintype.card α-(d+1)) ≤
      ((Fintype.card α).choose (d+1)-F.card) * (d+1) := by
  have sub : F⊆layer α (d+1) := fun A h => mem_layer.mpr (uni A h)
  simpa only [card_sdiff_of_subset sub,layer_card] using
    card_mul_le_card_mul (fun X Y => B X⊆Y)
      (s:=topRows F B d) (t:=layer α (d+1)\F)
      (fun _ h => fiber_bottom uni miss h)
      (fun _ h => fiber_top uni miss (mem_layer.mp (mem_sdiff.mp h).1))

/-- The cardinality bound of Claim 4.2. -/
theorem topRows_bound {F : Finset (Finset α)} {B : Finset α→Finset α}
    {d : ℕ} (uni : Uniform F (d+1)) (miss : ∀ A∈F, Missing F A (B A))
    (large : d+1 ≤ Fintype.card α) : (topRows F B d).card ≤ (Fintype.card α-1).choose d := by
  let n := Fintype.card α
  have rows : (topRows F B d).card ≤ F.card := card_le_card (filter_subset ..)
  have total : F.card ≤ n.choose (d+1) := (card_le_card (show F⊆layer α (d+1)
    from fun A h => mem_layer.mpr (uni A h))).trans_eq (layer_card _)
  have red := topRows_incidence uni miss
  have id := Nat.add_one_mul_choose_eq (n-1) d
  have pos : 0<n := by change d+1≤n at large; omega
  rw [Nat.sub_add_cancel pos] at id
  have hi : (topRows F B d).card * n ≤ n.choose (d+1)*(d+1) := by
    calc _ = (topRows F B d).card*(n-(d+1)) + (topRows F B d).card*(d+1) := by
           rw [←Nat.mul_add,Nat.sub_add_cancel large]
         _ ≤ (n.choose (d+1)-F.card)*(d+1) + F.card*(d+1) :=
           Nat.add_le_add red (Nat.mul_le_mul_right _ rows)
         _ = _ := by rw [←Nat.add_mul,Nat.sub_add_cancel total]
  rw [←id,Nat.mul_comm n] at hi
  exact Nat.le_of_mul_le_mul_right hi pos

end
end SmallVC.Polynomial
