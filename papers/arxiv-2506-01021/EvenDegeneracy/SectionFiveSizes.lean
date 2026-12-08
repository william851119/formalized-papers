import EvenDegeneracy.RemovalInputs

namespace EvenDegeneracy
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ}

namespace Stars.Side
theorem exposed_card (D : Stars.Side V s N) (η M : ℕ)
    (width : ∀j,(univ.filter (fun v=>D.block v=j)).card≤M) :
    (D.exposed η).card≤(2*η+1)*M := by
  let fiber : ℕ→Finset V := fun j=>univ.filter fun v=>D.block v=j
  have front : D.front η ⊆ (range (η+1)).biUnion fiber := by
    intro v hv
    exact mem_biUnion.mpr ⟨D.block v,mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hv).2),
      mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have smallFront : (D.front η).card≤(η+1)*M := (card_le_card front).trans (by
    simpa using card_biUnion_le_card_mul (range (η+1)) fiber M (fun j _=>width j))
  let indices : Finset (Fin N) := Finset.filter (fun (i : Fin N) => Nat.le (N - η) i.val) Finset.univ
  have endSize : (D.late η).card≤η := by
    rw [late,card_map]
    have sub : indices.image Fin.val⊆Ico (N-η) N := by
      intro t h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_Ico.mpr ⟨(mem_filter.mp hi).2,i.isLt⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at le
    have eq : indices=univ.filter (fun i : Fin N => N-η ≤ i.val) := by
      ext i; simp [indices]
    rw [←eq]
    omega
  have ends : D.lastBlocks η ⊆ (D.late η).biUnion (fun i=>fiber (D.block i)) := by
    intro v hv
    obtain ⟨i,hi,eq⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,eq.symm⟩⟩
  have smallEnd : (D.lastBlocks η).card≤η*M := (card_le_card ends).trans
    ((card_biUnion_le_card_mul _ _ M (fun i _=>width (D.block i))).trans (Nat.mul_le_mul_right M endSize))
  exact (card_le_card (inter_subset_right (s₁:=D.kept) (s₂:=D.front η∪D.lastBlocks η))).trans
    ((card_union_le _ _).trans ((Nat.add_le_add smallFront smallEnd).trans_eq (by ring)))
end Stars.Side

namespace OrderedBlocks.Plan
theorem side_width (D : OrderedBlocks.Plan V) (s : ℕ) (hs : 0<s) (G : SimpleGraph V)
    (ok : UW.Succeeds (UW.trace G (D.blocks s) hs univ 0 D.targets)) (j : ℕ) :
    (univ.filter (fun v=>(D.sideRun s hs G ok).side.block v=j)).card≤D.W.card/(s+1)+1 := by
  change (univ.filter (fun v:D.W=>OrderedBlocks.label D.W s v=j)).card≤_
  by_cases h : j<s+1
  · have eq := OrderedBlocks.vertex_card D.W s ⟨j,h⟩
    simp only [OrderedBlocks.vertices,card_map,attach_eq_univ] at eq
    change _=D.W.card/(s+1)+(if j<D.W.card%(s+1) then 1 else 0) at eq
    rw [eq]; split <;> omega
  · have eq : (univ.filter (fun v:D.W=>OrderedBlocks.label D.W s v=j))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have := (mem_filter.mp hv).2
      have := OrderedBlocks.label_bound D.W s v
      omega
    rw [eq]; simp

theorem exposed_upper (D : OrderedBlocks.Plan V) (s : ℕ) (hs : 0<s) (G : SimpleGraph V)
    (ok : UW.Succeeds (UW.trace G (D.blocks s) hs univ 0 D.targets)) (η : ℕ) :
    ((D.sideRun s hs G ok).side.exposed η).card≤(2*η+1)*(D.W.card/(s+1)+1) :=
  (D.sideRun s hs G ok).side.exposed_card η _ (D.side_width s hs G ok)
end OrderedBlocks.Plan

namespace UW.Prefix
theorem row_count (F : Prefix V s) (extra : Bool) (P : Finset V) :
    Fintype.card ((F.grid extra).Index P)≤(Fintype.card V+1)^2 := by
  let n := Fintype.card V
  have capped : F.order.length≤n := by
    simpa [n] using Fintype.card_le_of_injective F.order.get (List.nodup_iff_injective_get.mp F.order_nodup)
  have capP : P.card≤n := card_le_univ P
  let D := F.grid extra
  have key : Fintype.card D.Key≤(F.order.length+extra.toNat)*n := by
    simpa [Grid.Key,n] using (Fintype.card_le_of_injective (Subtype.val : D.Key→Fin (F.order.length+extra.toNat)×V)
      Subtype.val_injective)
  have e : extra.toNat≤1 := by cases extra <;> decide
  have le := key.trans (Nat.mul_le_mul_right n (show F.order.length+extra.toNat≤n+1 by omega))
  change Fintype.card (Option (P⊕D.Key))≤(n+1)^2
  simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_coe]
  nlinarith
end UW.Prefix

end
end EvenDegeneracy
