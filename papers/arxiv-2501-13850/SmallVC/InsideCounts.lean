import SmallVC.InsideGraph

namespace SmallVC
open Finset
variable {α : Type*} [DecidableEq α]

/-- Count a fiber of the fourth and fifth classes. If the fiber uses all
|J| available labels, its outside core has degree at most |J|. -/
theorem coreGroup_bound {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J C : Finset α} {d : ℕ} (hd : 0<d) (non : J.Nonempty) (uniform : Uniform F (d+1))
    (missing : ∀ X∈F, Missing F X (w X)) :
    (coreGroup F w J d C).card ≤ J.card ∧
      ((coreGroup F w J d C).card = J.card → ((outsideEdges F J).filter (C ⊆ ·)).card ≤ J.card) := by
  classical
  let G := coreGroup F w J d C
  let L := G.filter (fun A => w A = C)
  let B := G.filter (fun A => w A ≠ C)
  let P := corePairs F w J d C
  let V := P.biUnion id
  have split : L.card + B.card = G.card := card_filter_add_card_filter_not ..
  have pCount : P.card = L.card := corePairs_fiber missing
  have vSub : V ⊆ J := corePairs_inside
  have vPlus : (J \ V).card + V.card = J.card := by
    rw [card_sdiff_of_subset vSub,Nat.sub_add_cancel (card_le_card vSub)]
  let tag (A : Finset α) := if h : A ∈ B then
    (coreGroup_large hd uniform missing (mem_filter.mp h).1 (mem_filter.mp h).2).choose else non.choose
  have spec {A} (h : A∈B) : tag A∈J ∧ w A=insert (tag A) C ∧ (w A).card=d := by
    simpa only [tag,dif_pos h] using
      (coreGroup_large hd uniform missing (mem_filter.mp h).1 (mem_filter.mp h).2).choose_spec
  have family {A} (h : A∈B) : A∈F := group_mem_family (mem_filter.mp h).1
  have same {A X} (a : A∈B) (x : X∈F) (fits : insert (tag A) C ⊆ X) : A=X :=
    (missing A (family a)).unique_superset uniform (family a) x (spec a).2.2 ((spec a).2.1 ▸ fits)
  have inj : Set.InjOn tag (B : Set _) := by
    intro A a X x eq
    apply same a (family x)
    rw [eq,←(spec x).2.1]
    exact (missing X (family x)).1
  have target : ∀ A∈B, tag A∈J \ V := by
    intro A a
    refine mem_sdiff.mpr ⟨(spec a).1,?_⟩
    intro v
    obtain ⟨D,hD,jD⟩ := mem_biUnion.mp v
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hD
    obtain ⟨gX,wx⟩ := mem_filter.mp hX
    have xF := group_mem_family gX
    have eq := same a xF (insert_subset (mem_inter.mp jD).1 (wx ▸ (missing X xF).1))
    exact (mem_filter.mp a).2 (eq ▸ wx)
  have bigCount := card_le_card_of_injOn tag (fun _ h => target _ h) inj
  have pairCount {a b c : α} (ab : a≠b) (ac : a≠c) (bc : b≠c)
      (shape : P = {({a,b}:Finset α),{b,c},{a,c}}) : P.card ≤ V.card := by
    have subset : ({a,b,c}:Finset α) ⊆ V := by
      have p : ({a,b}:Finset α) ∈ P := shape ▸ mem_insert_self ..
      have q : ({a,c}:Finset α) ∈ P := by rw [shape]; simp
      exact insert_subset (mem_biUnion.mpr ⟨_,p,mem_insert_self ..⟩)
        (insert_subset (mem_biUnion.mpr ⟨_,p,by simp⟩) (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨_,q,by simp⟩)))
    have cap := card_le_card subset
    have three : ({a,b,c}:Finset α).card = 3 := by simp [ab,ac,bc]
    have lim : P.card ≤ 3 := by rw [shape]; exact (card_insert_le ..).trans (by have := card_insert_le ({b,c}:Finset α) {({a,c}:Finset α)}; simp only [card_singleton] at this; omega)
    omega
  by_cases empty : P = ∅
  · have lzero : L.card = 0 := pCount ▸ card_eq_zero.mpr empty
    have vmax := card_le_card (show B.image tag ⊆ J from image_subset_iff.mpr (fun A a => (spec a).1))
    have labels := card_image_of_injOn inj
    rw [labels] at vmax
    refine ⟨by change G.card ≤ J.card; omega,?_⟩
    intro full
    have covers : B.image tag = J := eq_of_subset_of_card_le
      (image_subset_iff.mpr (fun A a => (spec a).1)) (by rw [labels]; change G.card=J.card at full; omega)
    have trace : (outsideEdges F J).filter (C ⊆ ·) ⊆ B.image (· \ J) := by
      intro E mem
      obtain ⟨edge,ce⟩ := mem_filter.mp mem
      obtain ⟨j,hj,lift,_⟩ := outsideEdge_hits_pairs (d:=d) missing edge ce
      obtain ⟨A,a,eq⟩ := mem_image.mp (show j∈B.image tag from covers ▸ hj)
      have fits : insert (tag A) C ⊆ insert j E := eq ▸ insert_subset_insert _ ce
      have recovers := same a lift fits
      have disj : Disjoint E J := by
        obtain ⟨X,_,rfl⟩ := mem_image.mp edge
        exact disjoint_sdiff_self_left
      refine mem_image.mpr ⟨A,a,?_⟩
      ext x
      by_cases xj : x∈J
      · simp [xj,show x∉E from fun e => Finset.disjoint_left.mp disj e xj]
      · have ne : x≠j := fun h => xj (h ▸ hj)
        simp [recovers,ne,xj]
    exact (card_le_card trace).trans (card_image_le.trans vmax)
  · have pne := nonempty_iff_ne_empty.mpr empty
    by_cases star : ∃ a, ∀ D∈P, a∈D
    · obtain ⟨a,all_⟩ := star
      have strict : P.card < V.card := star_pairs_card_lt (corePairs_uniform missing) pne all_
      have gap : G.card < J.card := by omega
      exact ⟨gap.le,fun eq => (gap.ne eq).elim⟩
    · obtain h|⟨a,b,c,ab,ac,bc,shape⟩ :=
        intersecting_pairs (corePairs_uniform missing) (corePairs_meet missing) pne
      · exact (star h).elim
      have lim := pairCount ab ac bc shape
      refine ⟨by change G.card ≤ J.card; omega,?_⟩
      intro _
      have zero : (outsideEdges F J).filter (C ⊆ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro E mem
        obtain ⟨j,_,_,all_⟩ := outsideEdge_hits_pairs (d:=d) missing (mem_filter.mp mem).1 (mem_filter.mp mem).2
        exact star ⟨j,all_⟩
      simp [zero]

end SmallVC
