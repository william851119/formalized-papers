import SmallVC.UpperCollisions

namespace SmallVC
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

def partMap (w : Finset α → Finset α) (J : Finset α) (d : ℕ) (A : Finset α) :=
  if (w A).card=d then w A else A\J

def partFiber (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (d : ℕ)
    (D : Finset α) := (partTwo F w J d ∪ partThree F w J d).filter (fun A => partMap w J d A=D)

def repeatedEdges (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α) (d : ℕ) :=
  ((univ\J).powersetCard d).filter (fun D => 1<(partFiber F w J d D).card)

private theorem partMap_mem {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J A : Finset α} {d : ℕ} (hd : 2≤d) (uniform : Uniform F (d+1))
    (wit : ∀ A∈F, Missing F A (w A)) (ha : A∈partTwo F w J d ∪ partThree F w J d) :
    A∈F ∧ partMap w J d A⊆A ∧ partMap w J d A ∈ (univ\J).powersetCard d := by
  obtain h|h := mem_union.mp ha
  · obtain ⟨af,dis,card⟩ := mem_filter.mp h
    rw [partMap,if_pos card]
    exact ⟨af,(wit A af).1,mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
      ⟨mem_univ _,disjoint_left.mp dis hx⟩,card⟩⟩
  · obtain ⟨af,one,_,card⟩ := mem_filter.mp h
    have size := uniform A af
    have count := card_sdiff_add_card_inter A J
    rw [partMap,if_neg (by omega)]
    exact ⟨af,sdiff_subset,mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,by omega⟩⟩

private theorem repeated_member {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D A : Finset α} {d : ℕ} (hd : 2≤d) (uniform : Uniform F (d+1))
    (wit : ∀ A∈F, Missing F A (w A)) (rep : D∈repeatedEdges F w J d)
    (ha : A∈partFiber F w J d D) :
    A∈F ∧ w A⊆D ∧ (w A).card+1=d ∧ ∃ j∈J, A=insert j D := by
  obtain ⟨group,mapEq⟩ := mem_filter.mp ha
  have af := (partMap_mem hd uniform wit group).1
  have small : (w A).card≠d := by
    intro big
    obtain ⟨X,hX,ne⟩ := exists_mem_ne (mem_filter.mp rep).2 A
    obtain ⟨hX,xe⟩ := mem_filter.mp hX
    obtain ⟨xf,sub,_⟩ := partMap_mem hd uniform wit hX
    rw [partMap,if_pos big] at mapEq
    exact ne ((wit A af).unique_superset uniform af xf big ((mapEq.trans xe.symm) ▸ sub)).symm
  have three : A∈partThree F w J d := (mem_union.mp group).resolve_left
    fun h => small (mem_filter.mp h).2.2
  obtain ⟨_,one,dis,sz⟩ := mem_filter.mp three
  rw [partMap,if_neg small] at mapEq
  subst D
  exact ⟨af,fun x hx => mem_sdiff.mpr ⟨(wit A af).1 hx,disjoint_left.mp dis hx⟩,
    by omega,split_one one⟩

theorem repeated_collision {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D : Finset α} {d : ℕ} (hd : 2≤d) (uniform : Uniform F (d+1))
    (wit : ∀ A∈F, Missing F A (w A)) (rep : D∈repeatedEdges F w J d) :
    Nonempty (Collision F w J D d) := by
  obtain ⟨outside,big⟩ := mem_filter.mp rep
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp outside
  obtain ⟨A,hA,X,hX,ne⟩ := one_lt_card.mp big
  obtain ⟨a,asub,ac,j,jJ,rfl⟩ := repeated_member hd uniform wit rep hA
  obtain ⟨x,xsub,xc,k,kJ,rfl⟩ := repeated_member hd uniform wit rep hX
  exact ⟨⟨disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (sub hx)).2),sz,j,k,jJ,kJ,
    (fun eq => ne (congrArg (fun y => insert y D) eq)),a,x,asub,xsub,ac,xc⟩⟩

theorem count_part_fibers {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J : Finset α} {d M : ℕ} (hd : 2≤d) (uniform : Uniform F (d+1))
    (wit : ∀ A∈F, Missing F A (w A)) (fib : ∀ W, (F.filter (fun A => w A=W)).card≤M) :
    (partTwo F w J d ∪ partThree F w J d).card ≤ (univ\J).card.choose d +
      (repeatedEdges F w J d).card*(d*M) := by
  let U := (univ\J).powersetCard d
  let L := repeatedEdges F w J d
  let f := partFiber F w J d
  have big {D} (h : D∈L) : (f D).card ≤ d*M := by
    have sub : f D ⊆ F.filter (fun X => w X∈D.powersetCard (d-1)) := by
      intro X hx
      obtain ⟨xf,ws,sz,_⟩ := repeated_member hd uniform wit h hx
      exact mem_filter.mpr ⟨xf,mem_powersetCard.mpr ⟨ws,by omega⟩⟩
    have count := (card_le_card sub).trans (witness_count fib)
    have ds := (mem_powersetCard.mp (mem_filter.mp h).1).2
    simpa only [card_powersetCard,ds,Nat.choose_symm (show 1≤d by omega),Nat.choose_one_right] using count
  have small {D} (h : D∈U\L) : (f D).card≤1 := by
    apply Nat.le_of_not_gt (fun large => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,large⟩))
  have sub : L⊆U := filter_subset ..
  calc
    _ = ∑ D∈U, (f D).card := card_eq_sum_card_fiberwise (fun x hx => (partMap_mem hd uniform wit hx).2.2)
    _ = (∑ D∈U\L, (f D).card) + ∑ D∈L, (f D).card := (sum_sdiff sub).symm
    _ ≤ (∑ _D∈U\L, 1) + ∑ _D∈L, d*M :=
      Nat.add_le_add (sum_le_sum fun _ h => small h) (sum_le_sum fun _ h => big h)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      have := card_le_card (show U\L ⊆ U from sdiff_subset)
      rw [show U.card=(univ\J).card.choose d from card_powersetCard ..] at this
      exact Nat.add_le_add_right this _

end
end SmallVC
