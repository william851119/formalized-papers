import SmallVC.PolynomialNeighborhood
import SmallVC.PolynomialGreedy
import SmallVC.Sunflower

namespace SmallVC.Polynomial
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

def initialPool (F : Finset (Finset α)) (B : Finset α→Finset α) (d : ℕ) :=
  (layer α (d+1)\F).filter (fun X => ∀ A∈F, (B A).card≤d-3 → (A∩X).card<d)

theorem pool_subset {F : Finset (Finset α)} {B : Finset α→Finset α} {d : ℕ} :
    initialPool F B d ⊆ layer α (d+1)\F := filter_subset ..

theorem pool_uniform {F : Finset (Finset α)} {B : Finset α→Finset α} {d : ℕ} :
    Uniform (initialPool F B d) (d+1) := fun _ h => mem_layer.mp (mem_sdiff.mp (pool_subset h)).1

def traceBound (d : ℕ) := ((d+3)*(d+1)+1)^(d+1)

theorem small_rows {F : Finset (Finset α)} {B : Finset α→Finset α} {d : ℕ}
    (uni : Uniform F (d+1)) (largest : ∀ A∈F, LargestMissing F A (B A))
    (pos : 1≤Fintype.card α) (k : ℕ) :
    (F.filter (fun A => (B A).card≤k)).card ≤ (k+1)*(Fintype.card α)^k*traceBound d := by
  let group (i : ℕ) := F.filter (fun A => (B A).card=i)
  have sub : F.filter (fun A => (B A).card≤k) ⊆ (range (k+1)).biUnion group := by
    intro A ha
    obtain ⟨af,small⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega : (B A).card<k+1),mem_filter.mpr ⟨af,rfl⟩⟩
  have bound (i) (hi : i∈range (k+1)) : (group i).card≤(Fintype.card α)^k*traceBound d := by
    apply (claim3_2_sizes uni largest i).trans
    exact Nat.mul_le_mul_right _ ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right pos (by
      have := mem_range.mp hi; omega)))
  simpa [Nat.mul_assoc] using (card_le_card sub).trans (biUnion_card_bound _ _ bound)

theorem initial_loss {F : Finset (Finset α)} {B : Finset α→Finset α} {d : ℕ}
    (uni : Uniform F (d+1)) (largest : ∀ A∈F, LargestMissing F A (B A))
    (pos : 1≤Fintype.card α) :
    ((layer α (d+1)\F)\initialPool F B d).card ≤
      ((d-3+1)*(Fintype.card α)^(d-3)*traceBound d)*((d+1)*Fintype.card α) := by
  let S := F.filter fun A => (B A).card≤d-3
  let C := layer α (d+1)\F
  let G (A : Finset α) := C.filter fun X => d≤(A∩X).card
  have bound (A) (ha : A∈S) : (G A).card≤(d+1)*Fintype.card α :=
    neighborhood_count (fun _ h => mem_layer.mp (mem_sdiff.mp h).1) (uni A (mem_filter.mp ha).1)
  have sub : C\initialPool F B d ⊆ S.biUnion G := by
    intro X hx
    obtain ⟨xc,out⟩ := mem_sdiff.mp hx
    by_contra not
    apply out
    refine mem_filter.mpr ⟨xc,fun A ha sz => lt_of_not_ge fun large => not ?_⟩
    exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨ha,sz⟩,mem_filter.mpr ⟨xc,large⟩⟩
  exact ((card_le_card sub).trans (biUnion_card_bound _ _ bound)).trans
    (Nat.mul_le_mul_right _ (small_rows uni largest pos _))

theorem selection_cost {F : Finset (Finset α)} {B : Finset α→Finset α} {d γ : ℕ}
    (uni : Uniform F (d+1)) (pos : 1≤Fintype.card α) (hd : 4≤d)
    {Y Z : Finset α} (hy : Y∈initialPool F B d) (hz : Z∈Y.powersetCard d)
    (light : Z∉heavyFaces F B d γ) :
    ((initialPool F B d).filter (incompatible d F B Y Z)).card ≤
       (d+1)*Fintype.card α+(1+γ)*(Fintype.card α)^3 := by
  let n := Fintype.card α
  let U := initialPool F B d
  let small := F.filter (fun A => Z⊆A ∧ (B A).card=d-2)
  let big := (F.filter (Z⊆·)).filter (fun A => d-1≤(B A).card)
  let hits (A : Finset α) := U.filter (fun X => B A⊆X)
  let near := U.filter (fun X => d≤(Y∩X).card)
  have sz := (mem_powersetCard.mp hz).2
  have sc : small.card ≤ γ := by
    by_contra! above
    exact light (mem_filter.mpr ⟨mem_layer.mpr sz,above.le⟩)
  have bc : big.card≤n := (card_le_card (filter_subset ..)).trans
      (by simpa [sz,n] using containing_count uni Z)
  have cap (A) (v : ℕ) (a : d+1-(B A).card≤v) : (hits A).card≤n^v :=
    (containing_count pool_uniform (B A)).trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right pos a))
  have bcap : (big.biUnion hits).card ≤ n*n^2 :=
    (biUnion_card_bound _ _ (fun A ha => cap A 2 (by have := (mem_filter.mp ha).2; omega))).trans
      (Nat.mul_le_mul_right _ bc)
  have scap : (small.biUnion hits).card ≤ γ*n^3 :=
    (biUnion_card_bound _ _ (fun A ha => cap A 3 (by have := (mem_filter.mp ha).2.2; omega))).trans
      (Nat.mul_le_mul_right _ sc)
  have ncap : near.card≤(d+1)*n := neighborhood_count pool_uniform (pool_uniform Y hy)
  have sub : U.filter (incompatible d F B Y Z) ⊆ near∪big.biUnion hits∪small.biUnion hits := by
    intro X hx
    obtain ⟨xu,hit⟩ := mem_filter.mp hx
    rcases hit with first|⟨A,af,mark,other⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨xu,first⟩))
    · have za : Z⊆A := mark ▸ inter_subset_left
      have bx : B A⊆X := other ▸ inter_subset_right
      have hitsA : X∈hits A := mem_filter.mpr ⟨xu,bx⟩
      by_cases large : d-1≤(B A).card
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨A,mem_filter.mpr ⟨mem_filter.mpr ⟨af,za⟩,large⟩,hitsA⟩))
      · have enough : ¬(B A).card≤d-3 := by
          intro low
          have no := (mem_filter.mp hy).2 A af low
          rw [mark,sz] at no
          omega
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨A,mem_filter.mpr ⟨af,za,by omega⟩,hitsA⟩)
  calc _ ≤ _ := card_le_card sub
       _ ≤ near.card+(big.biUnion hits).card+(small.biUnion hits).card :=
         (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
       _ ≤ (d+1)*n+n*n^2+γ*n^3 := Nat.add_le_add (Nat.add_le_add ncap bcap) scap
       _ = _ := by dsimp only [n]; ring

end
end SmallVC.Polynomial
