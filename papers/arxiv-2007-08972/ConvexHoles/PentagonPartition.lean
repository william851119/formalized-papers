import ConvexHoles.PentagonIslands

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem sub_divided {A B C D : Finset (Space 2)} (ac : A⊆C) (bd : B⊆D)
    (whole : holes (A∪B) 5⊆holes (C∪D) 5) : dividedHoles A B ⊆ dividedHoles C D := by
  intro H h
  obtain ⟨inH,⟨a,al⟩,⟨b,br⟩⟩ := mem_filter.mp h
  obtain ⟨aH,aA⟩ := mem_inter.mp al
  obtain ⟨bH,bB⟩ := mem_inter.mp br
  exact mem_filter.mpr ⟨whole inH,⟨a,mem_inter.mpr ⟨aH,ac aA⟩⟩,⟨b,mem_inter.mpr ⟨bH,bd bB⟩⟩⟩

private theorem add_disjoint_cards {ι : Type*} [DecidableEq ι] {S T V : Finset ι}
    (s : S⊆V) (t : T⊆V) (dis : Disjoint S T) : S.card+T.card≤V.card := by
  rw [←card_union_of_disjoint dis]
  exact card_le_card (union_subset s t)

private theorem two_islands {A B C D : Finset (Space 2)} (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A∪B,∀b∈C∪D,L a<L b) :
    (holes (A∪B) 5).card+(holes (C∪D) 5).card≤(holes ((A∪C)∪(B∪D)) 5).card ∧
    (dividedHoles A B).card+(dividedHoles C D).card≤(dividedHoles (A∪C) (B∪D)).card := by
  let P := (A∪B)∪(C∪D)
  have eq : P=(A∪C)∪(B∪D) := by ext; simp only [P,mem_union]; tauto
  have dis : Disjoint (A∪B) (C∪D) := Finset.disjoint_left.mpr (fun x hx hy => (sep x hx x hy).false)
  have disH : Disjoint (holes (A∪B) 5) (holes (C∪D) 5) := by
    apply Finset.disjoint_left.mpr
    intro H hl hr
    obtain ⟨sz,sub,_⟩ := mem_holes.mp hl
    obtain ⟨x,xh⟩ := card_pos.mp (show 0<H.card by omega)
    exact Finset.disjoint_left.mp dis (sub xh) ((mem_holes.mp hr).2.1 xh)
  have left : holes (A∪B) 5 ⊆ holes ((A∪C)∪(B∪D)) 5 := by
    rw [←eq]
    exact holes_of_separation Finset.subset_union_left L (fun a ha x hx out =>
      sep a ha x ((mem_union.mp hx).resolve_left out)) 5
  have right : holes (C∪D) 5 ⊆ holes ((A∪C)∪(B∪D)) 5 := by
    rw [←eq]
    exact holes_of_separation Finset.subset_union_right (-L) (fun b hb x hx out =>
      neg_lt_neg (sep x ((mem_union.mp hx).resolve_right out) b hb)) 5
  exact ⟨add_disjoint_cards left right disH,
    add_disjoint_cards (sub_divided Finset.subset_union_left Finset.subset_union_left left)
      (sub_divided Finset.subset_union_right Finset.subset_union_right right)
      (disH.mono (filter_subset ..) (filter_subset ..))⟩

/-- Remove s disjoint balanced islands, counting same-side convex pieces and
pieces with a divided hole separately. This is the partition argument in
Aichholzer et al., Section 2. -/
theorem balanced_island_counts (structural : DividedPentagon) {r : ℕ} (hr : 5≤r)
    (X Y : Space 2 →ₗ[ℝ] ℝ) (ind : ∀u v : ℝ,u • X+v • Y=0 → u=0 ∧ v=0)
    (s : ℕ) (A B : Finset (Space 2)) (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,X a<X b) (ha : s*r≤A.card) (hb : s*r≤B.card) :
    ∃ j k : ℕ,j+k=s ∧ j*r.choose 5≤(holes (A∪B) 5).card ∧ k≤(dividedHoles A B).card := by
  induction s generalizing A B with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ s ih =>
    rw [Nat.succ_mul] at ha hb
    obtain ⟨L,c,_,_,ca,cb⟩ := balanced_halfplane A B gp X Y ind sep (by omega : 0<r) (by omega) (by omega)
    let A₁ := A.filter (fun x => L x<c)
    let B₁ := B.filter (fun x => L x<c)
    let A₂ := A\A₁
    let B₂ := B\B₁
    have hA : A₁∪A₂=A := union_sdiff_of_subset (filter_subset ..)
    have hB : B₁∪B₂=B := union_sdiff_of_subset (filter_subset ..)
    have s₁ : A₁⊆A := filter_subset ..
    have t₁ : B₁⊆B := filter_subset ..
    have s₂ : A₂⊆A := sdiff_subset
    have t₂ : B₂⊆B := sdiff_subset
    have split : ∀x∈A₁∪B₁,∀y∈A₂∪B₂,L x<L y := by
      intro x hx y hy
      have low : L x<c := (mem_union.mp hx).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
      apply low.trans_le
      rcases mem_union.mp hy with h|h
      · exact le_of_not_gt fun z => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨s₂ h,z⟩)
      · exact le_of_not_gt fun z => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨t₂ h,z⟩)
    obtain ⟨sumH,sumD⟩ := two_islands L split
    rw [hA,hB] at sumH sumD
    have ca₂ : A₂.card=A.card-r := (card_sdiff_of_subset s₁).trans (by rw [show A₁.card=r from ca])
    have cb₂ : B₂.card=B.card-r := (card_sdiff_of_subset t₁).trans (by rw [show B₁.card=r from cb])
    have gp₂ := generalPosition_subset gp (union_subset_union s₂ t₂)
    obtain ⟨j,k,eq,big,mix⟩ := ih A₂ B₂ gp₂ (fun a h b h' => sep a (s₂ h) b (t₂ h')) (by omega) (by omega)
    have sep₁ : ∀a∈A₁,∀b∈B₁,X a<X b := fun a h b h' => sep a (s₁ h) b (t₁ h')
    by_cases good : ConvexPosition A₁ ∨ ConvexPosition B₁
    · have rich : r.choose 5 ≤ (holes (A₁∪B₁) 5).card := by
        have hsum := separated_holes_sum X sep₁
        rcases good with g|g
        · have p := card_le_card (holes_of_convex_position A₁ g 5)
          rw [card_powersetCard,show A₁.card=r from ca] at p
          omega
        · have p := card_le_card (holes_of_convex_position B₁ g 5)
          rw [card_powersetCard,show B₁.card=r from cb] at p
          omega
      refine ⟨j+1,k,by omega,?_,by omega⟩
      rw [Nat.succ_mul]
      omega
    · obtain ⟨na,nb⟩ := not_or.mp good
      have gp₁ := generalPosition_subset gp (union_subset_union s₁ t₁)
      have positive := Finset.card_pos.mpr (structural A₁ B₁ gp₁ ⟨X,sep₁⟩ (ca ▸ hr) (cb ▸ hr) na nb)
      exact ⟨j,k+1,by omega,by omega,by omega⟩

end
end ConvexHoles
