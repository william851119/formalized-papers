import BrownErdosSos.PackingThinCosts

namespace BrownErdosSos.Packing.Thin
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*}

structure Costs (X I : Type*) where
  resources : Finset I
  scope : I→Finset X
  levels : Finset ℕ
  families : ℕ→Finset (Finset X)
  cap : ℕ→ℕ
  sizes : Finset ℕ
  hazards : ℕ→Finset (Finset X)

variable (G : Costs X I)

def remove (D : ℕ) (T : Finset X) :=
  ((G.resources.biUnion fun i=>trim (G.scope i) T D)∪
    G.levels.biUnion (fun j=>heavy (G.families j) T (G.cap j)))∪
    G.sizes.biUnion (fun j=>banned (G.hazards j) T)

def retained (D : ℕ) (T : Finset X) := T\remove G D T

theorem retained_resource (D : ℕ) (T : Finset X) {i} (hi : i∈G.resources) :
    (G.scope i∩retained G D T).card≤D := by
  apply trimmed_capacity _ T _ D sdiff_subset
  apply disjoint_left.mpr
  intro x hx ht
  exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,ht⟩)))

theorem retained_degree (D : ℕ) (T : Finset X) {j} (hj : j∈G.levels) {x} (hx : x∈retained G D T) :
    localDegree (G.families j) (retained G D T) x≤G.cap j := by
  apply (localDegree_mono _ (sdiff_subset (s:=T)) x).trans
  by_contra! large
  have heavy_hit : x∈heavy (G.families j) T (G.cap j) := mem_filter.mpr ⟨(mem_sdiff.mp hx).1,large⟩
  exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,heavy_hit⟩)))

theorem retained_safe (D : ℕ) (T : Finset X) {j} (hj : j∈G.sizes) {Q} (qh : Q∈G.hazards j)
    (nonempty : Q.Nonempty) : ¬Q⊆retained G D T := by
  intro inc
  obtain ⟨x,xQ⟩ := nonempty
  have ban : x∈banned (G.hazards j) T := mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨qh,inc.trans sdiff_subset⟩,xQ⟩
  exact (mem_sdiff.mp (inc xQ)).2 (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,ban⟩))

def utility (D : ℕ) (T : Finset X) : ℝ :=
  (T.card:ℝ) - ∑i∈G.resources,((trim (G.scope i) T D).card:ℝ)
     - ∑j∈G.levels,((heavy (G.families j) T (G.cap j)).card:ℝ)
     - ∑j∈G.sizes,((banned (G.hazards j) T).card:ℝ)

theorem utility_le (D : ℕ) (T : Finset X) : utility G D T≤(retained G D T).card := by
  let A := G.resources.biUnion fun i=>trim (G.scope i) T D
  let B := G.levels.biUnion fun j=>heavy (G.families j) T (G.cap j)
  let C := G.sizes.biUnion fun j=>banned (G.hazards j) T
  have a : A.card≤∑i∈G.resources,(trim (G.scope i) T D).card := card_biUnion_le
  have b : B.card≤∑j∈G.levels,(heavy (G.families j) T (G.cap j)).card := card_biUnion_le
  have c : C.card≤∑j∈G.sizes,(banned (G.hazards j) T).card := card_biUnion_le
  have rm : (remove G D T).card≤A.card+B.card+C.card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have sub := card_le_card_sdiff_add_card (s:=T) (t:=remove G D T)
  change T.card≤(retained G D T).card+_ at sub
  have keep : T.card≤(retained G D T).card+∑i∈G.resources,(trim (G.scope i) T D).card +
      (∑j∈G.levels,(heavy (G.families j) T (G.cap j)).card)+(∑j∈G.sizes,(banned (G.hazards j) T).card) := by
    omega
  unfold utility
  rw [sub_sub,sub_sub,sub_le_iff_le_add]
  exact_mod_cast (by omega :
    T.card≤(retained G D T).card+((∑i∈G.resources,(trim (G.scope i) T D).card)+
      ((∑j∈G.levels,(heavy (G.families j) T (G.cap j)).card)+(∑j∈G.sizes,(banned (G.hazards j) T).card))))

theorem select (D : ℕ) (E : Finset X) {q : ℝ} (lo : 0≤q) (hi : q≤1) (a : ℝ) (pos : 0<a)
    (scopes : ∀i∈G.resources,G.scope i⊆E)
    (gap : ∀i∈G.resources,(G.scope i).card*q+a≤D)
    (families : ∀j∈G.levels,∀Q∈G.families j,Q⊆E ∧ Q.card=j)
    (caps : ∀j∈G.levels,0<G.cap j)
    (hazards : ∀j∈G.sizes,∀Q∈G.hazards j,Q⊆E ∧ Q.card=j) :
    ∃T⊆E, E.card*q - (∑i∈G.resources,(G.scope i).card*q/a)
      - (∑j∈G.levels,(j:ℝ)*(G.families j).card*q^j/G.cap j)
      - (∑j∈G.sizes,(j:ℝ)*(G.hazards j).card*q^j) ≤ (retained G D T).card := by
  obtain ⟨T,sub,h⟩ := exists_ge_mean E lo hi (utility G D)
  refine ⟨T,sub,le_trans ?_ (h.trans (utility_le G D T))⟩
  unfold utility
  rw [mean_sub,mean_sub,mean_sub,mean_sum,mean_sum,mean_sum]
  have card : mean E q (fun T=>(T.card:ℝ))=E.card*q := by
    rw [←mean_inter E q E Subset.rfl]
    exact mean_congr E q fun T sub=>by rw [inter_eq_right.mpr sub]
  rw [card]
  apply sub_le_sub _ (sum_le_sum fun j hj=>banned_cost E _ lo hi _ (fun Q h=>(hazards j hj Q h).1) (fun Q h=>(hazards j hj Q h).2))
  apply sub_le_sub _ (sum_le_sum fun j hj=>heavy_cost E _ lo hi _ _ (caps j hj) (fun Q h=>(families j hj Q h).1) (fun Q h=>(families j hj Q h).2))
  exact sub_le_sub_left (sum_le_sum fun i hi'=>trim_cost E _ (scopes i hi') lo hi pos D (gap i hi')) _

end
end BrownErdosSos.Packing.Thin
