import KInversions.LexRank

namespace KInversions
open Finset
variable {n k : ℕ}

namespace BlockPerm

private def relabel (B : BlockPerm n k) (e : Equiv.Perm (Fin n))
    (fiber : ∀ x, headOfValue B.perm (e x)=headOfValue B.perm x)
    (first : ∀ i,e (blockHead B.perm i)=blockHead B.perm i) : BlockPerm n k where
  perm := B.perm.trans e
  color := B.color
  color_min i hi := by
    have old := (leftMin_relabel B.perm e fiber first i).mp hi
    have eq := leftMin_iff_head.mp old
    have fix : e (B.perm i)=B.perm i := eq ▸ first i
    change (B.color (e (B.perm i))).val=0
    rw [fix]
    exact B.color_min i old

noncomputable def rankPerm (B : BlockPerm n k) : Equiv.Perm (Fin n) :=
  blockRank (headOfValue B.perm) B.color

private theorem rank_fiber (B : BlockPerm n k) (x : Fin n) :
    headOfValue B.perm (B.rankPerm x)=headOfValue B.perm x :=
  blockRank_fiber (headOfValue B.perm) B.color x

private theorem rank_first (B : BlockPerm n k) (i : Fin n) :
    B.rankPerm (blockHead B.perm i)=blockHead B.perm i := blockRank_first B i

private theorem unrank_fiber (B : BlockPerm n k) (x : Fin n) :
    headOfValue B.perm (B.rankPerm.symm x)=headOfValue B.perm x :=
  (B.rank_fiber (B.rankPerm.symm x)).symm.trans (congrArg _ (B.rankPerm.apply_symm_apply x))

private theorem unrank_first (B : BlockPerm n k) (i : Fin n) :
    B.rankPerm.symm (blockHead B.perm i)=blockHead B.perm i :=
  B.rankPerm.symm_apply_eq.mpr (B.rank_first i).symm

/-- Replace every value in a left-minimum block by the value at its
color-lexicographic rank, retaining the original color of each value. -/
noncomputable def beta (B : BlockPerm n k) := B.relabel B.rankPerm B.rank_fiber B.rank_first

/-- The paper's inverse ψ, using the inverse rank map of the recovered blocks. -/
noncomputable def unbeta (B : BlockPerm n k) :=
  B.relabel B.rankPerm.symm B.unrank_fiber B.unrank_first

theorem beta_labels (B : BlockPerm n k) : headOfValue B.beta.perm=headOfValue B.perm :=
  headOfValue_relabel B.perm B.rankPerm B.rank_fiber B.rank_first

theorem unbeta_labels (B : BlockPerm n k) : headOfValue B.unbeta.perm=headOfValue B.perm :=
  headOfValue_relabel B.perm B.rankPerm.symm B.unrank_fiber B.unrank_first

theorem unbeta_beta (B : BlockPerm n k) : B.beta.unbeta=B := by
  apply BlockPerm.ext
  · apply Equiv.ext
    intro i
    change (blockRank (headOfValue B.beta.perm) B.color).symm (B.rankPerm (B.perm i))=B.perm i
    rw [B.beta_labels]
    exact B.rankPerm.symm_apply_apply _
  · rfl

theorem beta_unbeta (B : BlockPerm n k) : B.unbeta.beta=B := by
  apply BlockPerm.ext
  · apply Equiv.ext
    intro i
    change blockRank (headOfValue B.unbeta.perm) B.color (B.rankPerm.symm (B.perm i))=B.perm i
    rw [B.unbeta_labels]
    exact B.rankPerm.apply_symm_apply _
  · rfl

theorem ranked_adjacent {B : BlockPerm n k} {i j : Fin n} (adj : j.val=i.val+1) :
    B.beta.perm i<B.beta.perm j ↔
      LexAsc (B.color (B.perm i)).val (B.perm i).val (B.color (B.perm j)).val (B.perm j).val := by
  by_cases same : blockHead B.perm i=blockHead B.perm j
  · exact blockRank_lt (headOfValue B.perm) B.color (B.perm i) (B.perm j) (by simpa using same)
  · have drop := adjacent_change adj same
    have hit := B.color_min j drop.1
    have hnew : LeftMin B.beta.perm j :=
      (leftMin_relabel B.perm B.rankPerm B.rank_fiber B.rank_first j).mpr drop.1
    have before : i<j := by change i.val<j.val; omega
    have dec := hnew i before
    have old : (B.perm j).val<(B.perm i).val := drop.2
    constructor
    · intro asc; exact (lt_asymm asc dec).elim
    · intro asc; unfold LexAsc at asc; omega

end BlockPerm

/-- Lemma 10. The blockwise increasing bijections and their inverses give
mutually inverse maps on block-colored permutations. -/
noncomputable def betaEquiv (n k : ℕ) : BlockPerm n k ≃ BlockPerm n k where
  toFun := BlockPerm.beta
  invFun := BlockPerm.unbeta
  left_inv := BlockPerm.unbeta_beta
  right_inv := BlockPerm.beta_unbeta

theorem beta_color (B : BlockPerm n k) : (betaEquiv n k B).color=B.color := rfl

theorem beta_leftMinSet (B : BlockPerm n k) :
    leftMinSet (betaEquiv n k B).perm=leftMinSet B.perm := by
  ext i
  simp only [mem_leftMinSet]
  exact leftMin_relabel B.perm B.rankPerm B.rank_fiber B.rank_first i

theorem beta_asc (B : BlockPerm n k) :
    permAscSet (betaEquiv n k B).perm=coloredAscSet B := by
  ext i
  simp only [permAscSet,coloredAscSet,mem_ascPositions]
  constructor
  · rintro ⟨j,adj,h⟩; exact ⟨j,adj,(BlockPerm.ranked_adjacent adj).mp h⟩
  · rintro ⟨j,adj,h⟩; exact ⟨j,adj,(BlockPerm.ranked_adjacent adj).mpr h⟩

/-- Lemma 2.1, with colors indexed by value. -/
theorem lemma2_1 (B : BlockPerm n k) :
    leftMinSet B.perm=leftMinSet (betaEquiv n k B).perm ∧
    coloredAscSet B=permAscSet (betaEquiv n k B).perm ∧
    ∀ x, (betaEquiv n k B).color x=B.color x :=
  ⟨(beta_leftMinSet B).symm,(beta_asc B).symm,fun _ => rfl⟩

theorem lemma10 (n k : ℕ) : Function.Bijective (BlockPerm.beta (n:=n) (k:=k)) :=
  (betaEquiv n k).bijective

end KInversions
