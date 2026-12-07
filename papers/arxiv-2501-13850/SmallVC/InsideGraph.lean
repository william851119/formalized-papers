import SmallVC.InsideCores

namespace SmallVC
open Finset
variable {α : Type*} [DecidableEq α]

def corePairs (F : Finset (Finset α)) (w : Finset α → Finset α) (J : Finset α)
    (d : ℕ) (C : Finset α) :=
  ((coreGroup F w J d C).filter (fun A => w A=C)).image fun A => A ∩ J

theorem corePairs_fiber {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J C : Finset α} {d : ℕ} (missing : ∀ X∈F, Missing F X (w X)) :
    (corePairs F w J d C).card = ((coreGroup F w J d C).filter (fun A => w A=C)).card := by
  apply card_image_of_injOn
  intro A ha B hb eq
  obtain ⟨ga,wa⟩ := mem_filter.mp ha
  obtain ⟨gb,wb⟩ := mem_filter.mp hb
  exact (coreGroup_small missing ga wa).2.trans <|
    (congrArg (fun s => C ∪ s) eq).trans (coreGroup_small missing gb wb).2.symm

theorem corePairs_uniform {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J C : Finset α} {d : ℕ} (missing : ∀ X∈F, Missing F X (w X)) :
    Uniform (corePairs F w J d C) 2 := by
  intro P hp
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
  exact (coreGroup_small missing (mem_filter.mp hA).1 (mem_filter.mp hA).2).1

theorem corePairs_inside {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J C : Finset α} {d : ℕ} : (corePairs F w J d C).biUnion id ⊆ J := by
  intro x hx
  obtain ⟨D,hD,xD⟩ := mem_biUnion.mp hx
  obtain ⟨A,_,rfl⟩ := mem_image.mp hD
  exact (mem_inter.mp xD).2

theorem corePairs_meet {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J C : Finset α} {d : ℕ} (missing : ∀ X∈F, Missing F X (w X)) :
    ((corePairs F w J d C : Finset (Finset α)) : Set (Finset α)).Intersecting := by
  intro P hp Q hq apart
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
  obtain ⟨ga,wa⟩ := mem_filter.mp ha
  obtain ⟨gb,wb⟩ := mem_filter.mp hb
  have sa := (coreGroup_small missing ga wa).2
  have sb := (coreGroup_small missing gb wb).2
  apply (missing A (group_mem_family ga)).2 B (group_mem_family gb)
  rw [wa]
  calc A ∩ B = (C ∪ (A ∩ J)) ∩ (C ∪ (B ∩ J)) := congrArg₂ (· ∩ ·) sa sb
       _ = C := by rw [←union_inter_distrib_left,disjoint_iff_inter_eq_empty.mp apart,union_empty]

/-- A lifted outside edge meeting the core must use a point of J common
to all the pairs of the auxiliary graph. -/
theorem outsideEdge_hits_pairs {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J C E : Finset α} {d : ℕ} (missing : ∀ X∈F, Missing F X (w X))
    (edge : E∈outsideEdges F J) (ce : C⊆E) :
    ∃ j∈J, insert j E∈F ∧ ∀ P∈corePairs F w J d C, j∈P := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp edge
  obtain ⟨xf,one⟩ := mem_filter.mp hX
  obtain ⟨j,only⟩ := card_eq_one.mp one
  have jm : j∈X ∩ J := only ▸ mem_singleton_self j
  have lift : insert j (X \ J) = X := by
    ext x
    by_cases jx : x∈J
    · simp only [mem_insert,mem_sdiff,not_true_eq_false,jx,and_false,or_false]
      exact ⟨fun eq => eq ▸ (mem_inter.mp jm).1,fun xX => mem_singleton.mp (only ▸ mem_inter.mpr ⟨xX,jx⟩)⟩
    · have ne : x≠j := fun eq => jx (eq ▸ (mem_inter.mp jm).2)
      simp [ne,jx]
  refine ⟨j,(mem_inter.mp jm).2,by rwa [lift],?_⟩
  intro P hP
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hP
  obtain ⟨ag,wa⟩ := mem_filter.mp ha
  by_contra no
  have shape := (coreGroup_small missing ag wa).2
  apply (missing A (group_mem_family ag)).2 X xf
  rw [wa]
  ext x
  constructor
  · intro h
    obtain ⟨xa,xx⟩ := mem_inter.mp h
    rcases mem_union.mp (show x∈C∪(A∩J) from shape ▸ xa) with xc|xj
    · exact xc
    · have eq : x=j := mem_singleton.mp (only ▸ mem_inter.mpr ⟨xx,(mem_inter.mp xj).2⟩)
      exact (no (eq ▸ xj)).elim
  · intro xc
    exact mem_inter.mpr ⟨shape ▸ mem_union_left _ xc,(mem_sdiff.mp (ce xc)).1⟩

end SmallVC
