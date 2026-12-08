import NearlyEven.RateValues

namespace NearlyEven
open Finset EvenDegeneracy.Random RateCorners
open scoped Classical
noncomputable section

private theorem corner_dominator {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ}
    (J : Instance V p n) : ∃ H : Instance V p n,
      (∀v,H.rate v=p ∨ H.rate v=1-p) ∧ J.failureProbability≤H.failureProbability := by
  let S : Finset (Coord V) := univ.map Function.Embedding.inr
  have vertex (v : V) : Sum.inr v∈S := mem_map.mpr ⟨v,mem_univ _,rfl⟩
  have off (e : Pair V) : Sum.inl e∉S := by simp [S]
  have valid : ∀ i∈S,min p (1-p)≤J.rates i ∧ J.rates i≤max p (1-p) := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_map.mp hi
    exact ⟨J.low v,J.high v⟩
  obtain ⟨ρ,fixed,ends,bound⟩ := improve J.fails S J.rates valid
  have ordered : min p (1-p)≤max p (1-p) := min_le_max
  let H : Instance V p n := {J with
    rate := fun v=>ρ (.inr v)
    low := fun v=>(ends _ (vertex v)).elim (fun eq=>eq.ge) (fun eq=>eq ▸ ordered)
    high := fun v=>(ends _ (vertex v)).elim (fun eq=>eq ▸ ordered) (fun eq=>eq.le)}
  have rates : H.rates=ρ := by
    funext i
    cases i with
    | inl e => exact (fixed _ (off e)).symm
    | inr v => rfl
  refine ⟨H,?_,?_⟩
  · intro v
    change ρ (.inr v)=p ∨ ρ (.inr v)=1-p
    have h := ends _ (vertex v)
    rcases le_total p (1-p) with le|le <;> simp [le] at h <;> tauto
  · change score J.rates J.fails≤score H.rates J.fails
    rwa [rates]

private def emptyFamily (p : ℝ) (hp : 0≤p) (hq : p≤1) (n : ℕ) : Instance (Fin n) p n where
  X := ∅
  B := univ
  disjoint := disjoint_empty_left _
  cover := by simp
  size_X := by simp
  size_B := by simp
  F := ∅
  subsets := by simp
  family_bound := by simp [Real.exp_nonneg]
  base := ⊥
  rate := fun _=>p
  low := fun _=>min_le_left ..
  high := fun _=>le_max_left ..
  p_nonneg := hp
  p_le_one := hq

/-- Definition 2.1 uses a maximum over instances of a fixed size. It is
attained, and an attaining instance can have only p and 1-p as bit rates. -/
theorem failureRate_attained {p : ℝ} (hp : 0≤p) (hq : p≤1) (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (J : Instance V p n),
      (∀v,J.rate v=p ∨ J.rate v=1-p) ∧ J.failureProbability=failureRate p n := by
  let k := (n^2+n).choose 2+(n^2+n)
  let values := (possibleScores p k).filter (fun t => ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (J : Instance V p n),(∀v,J.rate v=p ∨ J.rate v=1-p) ∧ t=J.failureProbability)
  have member (V : Type) [Fintype V] [DecidableEq V] (J : Instance V p n) (corner : ∀v,J.rate v=p ∨ J.rate v=1-p) :
      J.failureProbability∈values := by
    have limit : Fintype.card (Coord V)≤k := by
      change Fintype.card (Pair V⊕V)≤_
      rw [Fintype.card_sum,show Fintype.card (Pair V)=(Fintype.card V).choose 2 from Sym2.card_subtype_not_diag]
      exact Nat.add_le_add (Nat.choose_le_choose _ J.card_vertices) J.card_vertices
    refine mem_filter.mpr ⟨score_mem p limit J.rates ?_ J.fails,V,inferInstance,inferInstance,J,corner,rfl⟩
    rintro (e|v)
    · exact Or.inl rfl
    · exact corner v
  have nonempty : values.Nonempty := ⟨_,member _ (emptyFamily p hp hq n) (fun _=>Or.inl rfl)⟩
  obtain ⟨_,inst,dec,J,endpoint,attain⟩ := (mem_filter.mp (max'_mem values nonempty)).2
  refine ⟨_,inst,dec,J,endpoint,le_antisymm J.le_failureRate ?_⟩
  apply failureRate_le (prob_nonneg ..)
  intro W _ _ D
  obtain ⟨H,hc,large⟩ := corner_dominator D
  change D.failureProbability≤J.failureProbability
  rw [←attain]
  exact large.trans (le_max' _ _ (member W H hc))

end
end NearlyEven
