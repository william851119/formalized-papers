import EvenDegeneracy.Stars.ParityCount

namespace EvenDegeneracy.Stars.Side
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ} (D : Side V s N) (η : ℕ)

theorem sigma_disjoint (sep : 2*η≤N) :
    Disjoint (D.sigma0 η) (D.sigma1 η) ∧ Disjoint (D.sigma0 η) (D.sigma2 η) ∧
    Disjoint (D.sigma1 η) (D.sigma2 η) := by
  simp only [disjoint_left,sigma0,sigma1,sigma2,internal,cross,mem_sdiff,mem_edges]
  have kt : ∀ v∈D.rightOutside η,v∈D.kept := fun _ h=>(mem_sdiff.mp h).1
  have p : ∀v∈D.early η,v∉D.kept := fun _ h => D.early_not_kept h
  have l : ∀v∈D.late η,v∉D.kept := fun _ h => D.late_not_kept h
  have pl : ∀v∈D.early η,v∉D.late η := fun _ h => D.early_not_late sep h
  grind

/-- Observation 5.17. Each forward row owns an edge at its lower endpoint.
The early stars count Σ₁ once more, cancelling that region in characteristic two. -/
theorem observation5_17 (X : Pair V→Bit) (sep : 2*η≤N) :
    (∑v,D.principalReduced η X v)+(∑v,D.earlyReduced η X v) =
      parity X (D.sigma0 η ∪ D.sigma2 η) ∧
    parity X (D.sigma0 η ∪ D.sigma2 η) = parity X (internal D.kept) -
      parity X (internal (D.exposed η)) + (∑v,D.lateReduced η X v) := by
  obtain ⟨d01,d02,d12⟩ := D.sigma_disjoint η sep
  constructor
  · rw [D.sum_principal,D.sum_q₁,unobserved,parity_union X (disjoint_union_left.mpr ⟨d02,d12⟩),
      parity_union X d01,parity_union X d02]
    have h := bit_double (parity X (D.sigma1 η))
    linear_combination h
  · rw [D.sum_q₂,parity_union X d02]
    congr 1
    unfold sigma0 parity
    have inc : internal (D.exposed η) ⊆ internal D.kept := by
      intro e h
      obtain ⟨a,b⟩ := mem_edges.mp h
      exact mem_edges.mpr ⟨(mem_inter.mp a).1,(mem_inter.mp b).1⟩
    exact eq_sub_of_add_eq (sum_sdiff inc)

omit [Fintype V] [LinearOrder V] in
theorem cross_at {A B : Finset V} (disj : Disjoint A B) {v : V} (hv : v∈A) :
    ∀u, ((v∈A ∧ u∈B) ∨ (v∈B ∧ u∈A)) ↔ u∈B := by
  simp [hv,disjoint_left.mp disj hv]

private theorem star_rectangle {A B R : Finset V} (disj : Disjoint A B) {v : V} (hv : v∈A)
    (sub : B⊆R) : star v R ∩ cross A B = star v B := by
  unfold star cross
  rw [restrict_row (by intro a b; tauto)]
  apply row_congr
  intro u
  have := cross_at disj hv u
  have := @sub u
  tauto

/-- The two row restrictions used to apply the bipartite degree-parity lemma
in Claim 5.16. -/
theorem sigma1_rows (v : D.leftOutside η) (b : D.early η) :
    D.pRow η v ∩ D.sigma1 η = star v.val (D.early η) ∧
    D.q₁ η b ∩ D.sigma1 η = star b.val (D.leftOutside η) := by
  constructor
  · have sub : D.sigma1 η ⊆ D.unobserved η := fun _ h => mem_union_left _ (mem_union_right _ h)
    rw [pRow,inter_assoc,inter_eq_right.mpr sub,sigma1,cross_comm]
    unfold forward cross star
    rw [restrict_row (by intro a b; tauto)]
    apply row_congr
    intro u
    have incident := cross_at (D.disjoint_early_left η).symm v.prop u
    have order : u∈D.early η → v.val<u := fun h=> D.outside_later v.prop (D.early_front η h)
    tauto
  · exact star_rectangle (D.disjoint_early_left η) b.prop (Subset.refl _)

/-- The two row restrictions used to apply the bipartite degree-parity lemma
in Claim 5.18. -/
theorem sigma2_rows (v : D.rightOutside η) (b : D.late η) :
    D.q₀ η v ∩ D.sigma2 η = star v.val (D.late η) ∧
    D.q₂ η b ∩ D.sigma2 η = star b.val (D.rightOutside η) := by
  constructor
  · rw [sigma2,cross_comm]
    exact star_rectangle (D.disjoint_late_right η).symm v.prop subset_union_right
  · exact star_rectangle (D.disjoint_late_right η) b.prop (Subset.refl _)

end
end EvenDegeneracy.Stars.Side
