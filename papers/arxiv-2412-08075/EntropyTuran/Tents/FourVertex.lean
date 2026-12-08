import EntropyTuran.Tents.ApexLaw
import Mathlib.Tactic.FinCases

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {G : Finset (Finset V)}

/-- For a triple system, a copy of the complete four-vertex graph minus
one triple exists exactly when some four vertices span at least three edges. -/
def K4MinusFree (G : Finset (Finset V)) : Prop :=
  ∀ S : Finset V, S.card=4 → (G.filter (fun e => e ⊆ S)).card≤2

private def otherPositions (i : Fin 3) := (univ : Finset (Fin 3)).erase i

private theorem other_card (i : Fin 3) : (otherPositions i).card=2 := by
  simp [otherPositions,card_erase_of_mem]

private theorem incompatible (hu : Uniform G 3) (free : K4MinusFree G) (s : Ordered G 3)
    (v : V) {i j : Fin 3} (ne : i ≠ j) (hi : Fits G (otherPositions i) s v)
    (hj : Fits G (otherPositions j) s v) : False := by
  let t := s.tuple
  let base := univ.image t
  have baseEq : base = s.1.val := Ordered.vertices s
  have edge : base ∈ G := baseEq ▸ s.1.prop
  let side (l : Fin 3) := insert v ((otherPositions l).image t)
  have fresh : v∉base := by
    intro h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    by_cases e : b=i
    · exact hj.1 (mem_image_of_mem _ (mem_erase.mpr ⟨e ▸ ne, mem_univ _⟩))
    · exact hi.1 (mem_image_of_mem _ (mem_erase.mpr ⟨e,mem_univ _⟩))
  have sideEdge (l : Fin 3) (fit : Fits G (otherPositions l) s v) : side l ∈ G := by
    obtain ⟨out,E,hE,sub⟩ := fit
    have size : (side l).card=3 := by
      dsimp only [side,t]
      rw [card_insert_of_notMem out,card_image_of_injective _ s.tuple_injective,other_card]
    have eq : side l=E := eq_of_subset_of_card_le sub (by rw [hu E hE,size])
    rwa [eq]
  have missing (l : Fin 3) : t l ∉ side l := by
    intro h
    rcases mem_insert.mp h with e | h
    · exact fresh (e ▸ mem_image_of_mem t (mem_univ l))
    · obtain ⟨b,hb,eq⟩ := mem_image.mp h
      exact (mem_erase.mp hb).1 (s.tuple_injective eq)
  have distinct : side i ≠ side j := by
    intro eq
    apply missing i
    rw [eq]
    exact mem_insert_of_mem (mem_image_of_mem t (mem_erase.mpr ⟨ne,mem_univ _⟩))
  have diff (l : Fin 3) : side l ≠ base := fun eq => fresh (eq ▸ mem_insert_self _ _)
  let S := insert v base
  have size : S.card=4 := by dsimp only [S]; rw [card_insert_of_notMem fresh,hu base edge]
  have subside (l : Fin 3) : side l ⊆ S := insert_subset_insert _ (image_mono _ (erase_subset _ _))
  have sub : ({base,side i,side j} : Finset (Finset V)) ⊆ G.filter (fun e => e ⊆ S) := by
    intro E h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨edge,subset_insert _ _⟩
    · exact mem_filter.mpr ⟨sideEdge i hi,subside _⟩
    · exact mem_filter.mpr ⟨sideEdge j hj,subside _⟩
  have low := (card_le_card sub).trans (free S size)
  simp [distinct,(diff i).symm,(diff j).symm] at low

/-- Section 9.2. The three forests have disjoint supports: a common
sample of two of them would span three triples on four vertices. -/
theorem four_vertex_ratio [Fintype V] (hu : Uniform G 3) (free : K4MinusFree G)
    (P : Law (Ordered G 3)) (symm : Spectral.Symmetric P) : ratio P 1 ≤ 1/3 := by
  choose Q base view fit ent using (fun i : Fin 3 =>
    sample_apex P symm (otherPositions i) i (notMem_erase _ _))
  have cap : overlapAtMost 1 Q := by
    intro z
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact incompatible hu free z.1 z.2 ne (fit i z (mem_filter.mp hi).2) (fit j z (mem_filter.mp hj).2)
  obtain ⟨w,_,low⟩ := lemma3_9 (by decide : 0<1) Q cap
  let R := mixture w Q
  have old : push R Prod.fst=P := common_marginal w Q _ P base
  have marg : push R (apexView ∅) = marked P ∅ (0 : Fin 3) := by
    apply common_marginal
    intro i
    exact (marked_drop P (empty_subset _) (Q i) i (view i)).trans
      (marked_eq P symm ∅ (notMem_empty _) (notMem_empty _))
  have upper := apex_entropy_upper P symm ∅ 0 (notMem_empty _) R old marg
  have bound := low.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr upper) (Nat.cast_nonneg _))
  simp only [ent,other_card,card_empty,Nat.zero_add,Nat.cast_one,one_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,exp_add] at bound
  have inc : increment P 1 = faceEntropy P 1 := by simp [increment,faceEntropy_zero]
  rw [inc] at bound
  norm_num1 at bound
  have reduced : 3*exp (increment P 3) ≤ exp (faceEntropy P 1) :=
    le_of_mul_le_mul_left (by linarith only [bound] : exp (nats P)*_ ≤ exp (nats P)*_) (exp_pos _)
  change exp (increment P 3-faceEntropy P 1) ≤ 1/3
  rw [exp_sub,div_le_iff₀ (exp_pos _)]
  linarith

end
end EntropyTuran.Tents
