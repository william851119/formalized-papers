import RedBlue.BisectShift
import RedBlue.BisectAngle

namespace RedBlue
open ConvexHoles Finset
open scoped Classical
noncomputable section

/-- The bisecting line through the chosen red apex used before the two scans.
For even red cardinality one further red point lies on the line. For odd
cardinality only the apex does. In either case there is no blue boundary
point and the positive side contains at least half the blue points. -/
theorem bisect_at_red (R B : Finset (Space 2)) (dis : Disjoint R B)
    (gp : GeneralPosition (R∪B)) {a : Space 2} (ha : a∈R) (size : 2≤R.card) :
    ∃ L : Space 2 →ₗ[ℝ] ℝ, L≠0 ∧ (∀ x∈B, L x≠L a) ∧
      (R.filter (fun x => L a≤L x)).card=(R.card+2)/2 ∧
      (R.filter (fun x => L x≤L a)).card=(R.card+2)/2 ∧
      B.card ≤ 2*(B.filter (fun x => L a≤L x)).card := by
  let S := R.erase a
  have cnt : S.card=R.card-1 := card_erase_of_mem ha
  have sub : S⊆R∪B := (erase_subset ..).trans subset_union_left
  have noa : a∉S := by simp [S]
  have ap : a∈R∪B := mem_union_left _ ha
  have raw : ∃ L : Space 2 →ₗ[ℝ] ℝ, L≠0 ∧ (∀ x∈B, L x≠L a) ∧
      (S.filter (fun x => L x<L a)).card=S.card/2 ∧
      (S.filter (fun x => L a<L x)).card=S.card/2 := by
    by_cases odd : S.card%2=1
    · obtain ⟨L,q,nz,hq,tie,unique,l,r⟩ := bisect_odd_others gp ap sub noa
        (show S.card=2*(S.card/2)+1 by omega)
      refine ⟨L,nz,?_,?_,?_⟩
      · intro x hx eq
        have same := unique x (mem_union_right _ hx) eq
        exact same.elim (fun e => (disjoint_left.mp dis ha) (e ▸ hx))
          (fun e => (disjoint_left.mp dis ((mem_erase.mp hq).2)) (e ▸ hx))
      · have n : q∉S.filter (fun x => L x<L a) := by simp [tie]
        rwa [filter_erase,erase_eq_of_notMem n] at l
      · have n : q∉S.filter (fun x => L a<L x) := by simp [tie]
        rwa [filter_erase,erase_eq_of_notMem n] at r
    · obtain ⟨L,nz,avoid,l,r⟩ := bisect_even_others gp ap sub noa
        (show S.card=2*((S.card-2)/2)+2 by omega)
      refine ⟨L,nz,fun x hx => avoid x (mem_union_right _ hx) (fun e => disjoint_left.mp dis ha (e ▸ hx)),
        by omega,by omega⟩
  obtain ⟨L,nz,blue,left,right⟩ := raw
  have na : a∉R.filter (fun x => L x<L a) := by simp
  have nb : a∉R.filter (fun x => L a<L x) := by simp
  simp only [S,filter_erase,erase_eq_of_notMem na,erase_eq_of_notMem nb] at left right
  change (R.erase a).card=R.card-1 at cnt
  have low := card_filter_add_card_filter_not (s:=R) (fun x => L x<L a)
  have high := card_filter_add_card_filter_not (s:=R) (fun x => L a<L x)
  simp only [not_lt] at low high
  have lr : (R.filter (fun x => L a≤L x)).card=(R.card+2)/2 := by omega
  have rl : (R.filter (fun x => L x≤L a)).card=(R.card+2)/2 := by omega
  by_cases enough : B.card≤2*(B.filter (fun x => L a≤L x)).card
  · exact ⟨L,nz,blue,lr,rl,enough⟩
  · have sides := card_filter_add_card_filter_not (s:=B) (fun x => L a≤L x)
    simp only [not_le] at sides
    have other : (B.filter (fun x => L x<L a)).card≤(B.filter (fun x => L x≤L a)).card :=
      card_le_card (monotone_filter_right _ (fun _ _ h => le_of_lt h))
    refine ⟨-L,neg_ne_zero.mpr nz,?_,?_,?_,?_⟩
    · intro x hx
      simpa using blue x hx
    · simpa using rl
    · simpa using lr
    · simp only [LinearMap.neg_apply,neg_le_neg_iff]
      omega

end
end RedBlue
