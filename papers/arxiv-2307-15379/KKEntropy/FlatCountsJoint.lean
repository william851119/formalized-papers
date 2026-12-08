import KKEntropy.FlatCountsChange
import KKEntropy.FlatCountsSpanning

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

private theorem reindex_coeff {A B : Type*} (e : A ≃ B) (m : A →₀ ℕ) (g : Poly B K) :
    coeff m (rename e.symm g) = coeff (Finsupp.equivMapDomain e m) g := by
  have back : Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e m) = m := by ext j; simp
  conv_lhs => rw [←back]
  rw [Finsupp.equivMapDomain_eq_mapDomain,coeff_rename_mapDomain _ e.symm.injective]

/-- The three selected jet families jointly detect the earliest nonzero
Taylor coefficient. Successive replacements retain the longitudinal order
in each flat and preserve every previously selected block. -/
theorem select_at_joint (d : I → ℕ) {P : I → Type*} (x : ∀ i,P i → Fin (d i) → K)
    (tag : ∀ i,P i → ℕ) (a : ∀ i,P i → ℤ) (p : ∀ i,P i)
    (u : ∀ i,Exponent (d i)) (g : Poly (Blocks d) K) (n : ℕ)
    (bound : g.totalDegree≤n) (det : coeff (full d u) g ≠ 0)
    (earlier : ∀ i q,Vanishes (before (tag i) (a i) (p i) (full d u).degree q)
      (onBlock d i (x i q - x i (p i))) g) :
    ∃ v : ∀ i,Exponent (d i), (∀ i,v i ∈ selected (x i) (tag i) (a i) (p i) n) ∧
      coeff (full d v) g≠0 := by
  classical
  let good (v : ∀ i,Exponent (d i)) := (∀ i,(v i).degree=(u i).degree) ∧ coeff (full d v) g≠0
  let sel (i : I) := selected (x i) (tag i) (a i) (p i) n
  have step (v) (yes : good v) (i : I) : ∃ b ∈ sel i, good (Function.update v i b) := by
    let e := perm d i
    let f := rename e.symm g
    let h := otherOrders d v i
    have D : (exponent h (v i)).degree=(full d u).degree := calc
      _ = (full d v).degree := (reindex_degree e _).symm.trans (congrArg Finsupp.degree (perm_same d v i))
      _ = (full d u).degree := by simp only [full_degree,yes.1]
    have nz : coeff (exponent h (v i)) f≠0 := by
      dsimp only [f]
      rw [reindex_coeff,perm_same]
      exact yes.2
    have van (q : P i) : Vanishes (before (tag i) (a i) (p i) (exponent h (v i)).degree q)
        (coordinates 0 (x i q-x i (p i))) f := by
      rw [D,←onBlock_perm]
      exact (vanishes_rename e.symm _ g _).mpr (earlier i q)
    obtain ⟨b,hb,deg,new⟩ := replace_centered (x i) (tag i) (a i) (p i) h (v i) f
      ((totalDegree_rename_le ..).trans bound) van nz
    have small : (v i).degree≤n := calc
      _ ≤ ∑ j,(v j).degree := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
      _ = (full d v).degree := (full_degree ..).symm
      _ ≤ _ := (le_totalDegree (mem_support_iff.mpr yes.2)).trans bound
    refine ⟨b,mem_biUnion.mpr ⟨(v i).degree,mem_range.mpr (by omega),hb⟩,?_,?_⟩
    · intro j
      by_cases eq : j=i
      · subst j; simpa using deg.trans (yes.1 i)
      · simpa [Function.update_of_ne eq] using yes.1 j
    · dsimp only [f] at new
      rwa [reindex_coeff,perm_update] at new
  obtain ⟨v,ok,mem⟩ := FlatCounts.select_blocks good sel ⟨u,fun _ => rfl,det⟩ step
  exact ⟨v,mem,ok.2⟩

end
end KKEntropy.Questions.FlatCounts.Jets
