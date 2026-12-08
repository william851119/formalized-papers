import EdgeInducibility.SmallGraphLimits
import EdgeInducibility.TwoPartAutomorphisms

namespace EdgeInducibility.TwoParts
open SimpleGraph Finset Filter Real
open scoped Classical Topology
noncomputable section

abbrev star (t : ℕ) := graph false (Fin 1) (Fin t)
abbrev balanced (c : Bool) (t : ℕ) := graph c (Fin t) (Fin t)

/-- A copy of a graph with no isolated vertices is determined by its entire edge set. -/
theorem edge_set_count {V : Type*} [Fintype V] (G : SimpleGraph V) (present : ∀v,∃w,G.Adj v w) (m : ℕ) :
    edgeExtremum G m ≤ m.choose G.edgeFinset.card := by
  have cert : G.edgeFinset∈spanningSelections G G.edgeFinset.card := by
    refine mem_spanningSelections.mpr ⟨Subset.rfl,rfl,eq_univ_of_forall ?_⟩
    intro v
    obtain ⟨w,adj⟩ := present v
    exact (mem_ends ..).mpr ⟨s(v,w),G.mem_edgeFinset.mpr adj,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  exact (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨_,cert⟩)).trans (spanning_extremum G _ m)

theorem star_extremum {t : ℕ} (ht : 0<t) (m : ℕ) : edgeExtremum (star t) m=m.choose t := by
  apply le_antisymm
  · simpa [star,edges] using edge_set_count (star t) (no_isolates false 1 t (by decide) ht) m
  · simpa using host_lower false (a:=1) (by decide) ht 1 m

theorem star_fractional {t : ℕ} (ht : 0<t) : fractionalNumber (star t)=t := by
  obtain ⟨x,valid,eq⟩ := fractional_attained (star t)
  have unique (f : Fin 1 → ℝ) : ∑ i,f i=f 0 := by simp
  apply le_antisymm
  · have bound (i : Fin t) : x (.inr i)≤1-x (.inl 0) := by
      have h := valid.2 (.inl 0) (.inr i) True.intro
      linarith
    have sum := sum_le_sum (s:=univ) (fun i _ => bound i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    have ht' : (1:ℝ)≤t := by exact_mod_cast ht
    rw [←eq,Fintype.sum_sum_type,unique]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (valid.1 (.inl 0)).1]
  · let wt : Fin 1 ⊕ Fin t → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
    have h : FractionalIndependent (star t) wt := by
      constructor
      · rintro (a|b) <;> simp [wt]
      · rintro (a|a) (b|b) adj <;> simp [wt,star,graph] at *
    simpa [wt,Fintype.sum_sum_type] using fractional_sum_le (star t) wt h

/-- The star extremizers in Table 1; the formula holds for every t≥2. -/
theorem star_density {t : ℕ} (ht : 2≤t) : edgeInducibility (star t)=1/(2:ℝ)^t := by
  have pos : 0<t := by omega
  have auts : aut (star t)=t.factorial := by
    simpa [star] using aut_degrees (L:=Fin 1) (R:=Fin t) false (by simp; omega)
  rw [integer_normalization _ t (star_fractional pos) (fun m => (star_extremum pos m).le)]
  simp only [star_extremum pos,(choose_ratio_limit t).limsup_eq,auts]
  field_simp

/-- The balanced complete bipartite and split-graph families in Table 1. -/
theorem balanced_density (c : Bool) {t : ℕ} (ht : 2≤t) :
    edgeInducibility (balanced c t)=(if c then 1 else 2)/(2:ℝ)^t := by
  have pos : 0<t := by omega
  have α : fractionalNumber (balanced c t)=t := by simpa using fractional_balanced (L:=Fin t) c
  have cap (m : ℕ) : edgeExtremum (balanced c t) m ≤m.choose t :=
    (Nat.le_mul_of_pos_left _ t.factorial_pos).trans (balanced_count c t m)
  rw [integer_normalization _ t α cap, balanced_raw c t pos]
  have fp : (t.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
  cases c
  · haveI : Nonempty (Fin t) := ⟨⟨0,pos⟩⟩
    have au := aut_balanced (L:=Fin t)
    simp only [Fintype.card_fin] at au
    rw [au]
    push_cast
    field_simp
  · have au := aut_degrees (L:=Fin t) (R:=Fin t) true (by simp; omega)
    simp only [Fintype.card_fin] at au
    rw [au]
    push_cast
    field_simp
    simp

end
end EdgeInducibility.TwoParts
