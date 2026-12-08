import ColorfulKK.CayleyGraph

namespace ColorfulKK.Cayley
open Finset
noncomputable section

/-- The six standard unit vectors and the six-vector circuit in their
five-dimensional coordinate subspace. -/
private def unit6 (i : Fin 6) : Space 6 := fun j=>if j=i then 1 else 0
private def independentSix : Finset (Space 6) := univ.image unit6
private def circuitSix : Finset (Space 6) :=
  insert (fun j : Fin 6=>if j=5 then (0:ZMod 2) else 1) ((univ.erase (5 : Fin 6)).image unit6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem independent_counts :
    independentSix.card=6 ∧ ((independentSix.powersetCard 2).image shade).card=15 ∧
      ((independentSix.powersetCard 3).image shade).card=20 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem circuit_counts :
    circuitSix.card=6 ∧ ((circuitSix.powersetCard 2).image shade).card=15 ∧
      ((circuitSix.powersetCard 3).image shade).card=10 := by decide

private def extend6 (k : ℕ) : Space 6 →+ Space k where
  toFun x j := if h : j.val<6 then x ⟨j.val,h⟩ else 0
  map_zero' := by funext j; split <;> rfl
  map_add' x y := by funext j; simp only [Pi.add_apply]; split <;> simp

private theorem extend6_injective {k : ℕ} (hk : 6≤k) : Function.Injective (extend6 k) := by
  intro x y h; funext j
  have atj := congrFun h (Fin.castLE hk j)
  simpa [extend6,j.isLt] using atj

private def embed6 {k : ℕ} (hk : 6≤k) : Space 6 ↪ Space k := ⟨extend6 k,extend6_injective hk⟩

private theorem shade_map6 {k : ℕ} (hk : 6≤k) (S : Finset (Space 6)) :
    shade (S.map (embed6 hk))=extend6 k (shade S) := by
  simp [shade,Finset.sum_map,map_sum,embed6]

private theorem image6 {k : ℕ} (hk : 6≤k) (S : Finset (Space 6)) (n : ℕ) :
    (((S.map (embed6 hk)).powersetCard n).image shade).card=((S.powersetCard n).image shade).card := by
  classical
  have eq : ((S.map (embed6 hk)).powersetCard n).image shade=((S.powersetCard n).image shade).map (embed6 hk) := by
    ext x; rw [powersetCard_map]
    simp only [mem_image,mem_map,RelEmbedding.coe_toEmbedding,mapEmbedding_apply]
    constructor
    · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
      exact ⟨shade T,⟨T,hT,rfl⟩,(shade_map6 hk T).symm⟩
    · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
      exact ⟨_,⟨T,hT,rfl⟩,shade_map6 hk T⟩
  rw [eq,card_map]

open scoped Classical in
private theorem count_at_six (k : ℕ) (S : Finset (Space k)) (size : S.card=6)
    (pairs : ((S.powersetCard 2).image shade).card=15) (M : ℕ)
    (triples : ((S.powersetCard 3).image shade).card=M) :
    S∈cliques (Space k) 6 ∧ (univ.filter (fun u=>u∉S ∧ Rainbow (insert u S))).card=2^k-(6+M) := by
  classical
  have rain : Rainbow S := card_image_iff.mp (by rw [card_powersetCard,size,pairs]; decide)
  have two (x : Space k) : x+x=0 := funext (fun i=>CharTwo.add_self_eq_zero (x i))
  have eq : univ.filter (fun u=>u∉S ∧ Rainbow (insert u S))=univ \ (S ∪ (S.powersetCard 3).image shade) := by
    ext x
    by_cases hx : x∈S
    · simp [hx]
    · simp [hx,insert_safe two rain hx]
  refine ⟨mem_cliques.mpr ⟨size,rain⟩,?_⟩
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,space_card,card_union_of_disjoint (triples_avoid two rain),size,triples]

open scoped Classical in
/-- Two rainbow six-sets have different seven-vertex extension counts.
The six-point circuit has ten triple sums; the six independent unit vectors
have twenty. Zero-padding realizes the same six-sets in every dimension at least six. -/
theorem six_extension_variation (k : ℕ) (hk : 6≤k) :
    ∃S∈cliques (Space k) 6, ∃T∈cliques (Space k) 6,
      (univ.filter (fun u=>u∉S ∧ Rainbow (insert u S))).card=2^k-16 ∧
      (univ.filter (fun u=>u∉T ∧ Rainbow (insert u T))).card=2^k-26 ∧
      2^k-16≠2^k-26 := by
  let f := embed6 hk
  obtain ⟨cr,cs⟩ := count_at_six k (circuitSix.map f) ((card_map ..).trans circuit_counts.1)
    ((image6 hk circuitSix 2).trans circuit_counts.2.1) 10 ((image6 hk circuitSix 3).trans circuit_counts.2.2)
  obtain ⟨ir,ins⟩ := count_at_six k (independentSix.map f) ((card_map ..).trans independent_counts.1)
    ((image6 hk independentSix 2).trans independent_counts.2.1) 20 ((image6 hk independentSix 3).trans independent_counts.2.2)
  refine ⟨circuitSix.map f,cr,independentSix.map f,ir,cs,ins,?_⟩
  have large : (64:ℕ)≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  omega

end
end ColorfulKK.Cayley
