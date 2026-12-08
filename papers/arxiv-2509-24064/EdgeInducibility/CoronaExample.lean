import EdgeInducibility.Corona

namespace EdgeInducibility
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

theorem complete_vertexInducibility (V : Type*) [Fintype V] : vertexInducibility (⊤ : SimpleGraph V)=1 := by
  let G : SimpleGraph V := ⊤
  have maxCount (n : ℕ) : vertexExtremum G n=n.choose (Fintype.card V) := by
    have all : (univ : Finset (Fin n)).powersetCard (Fintype.card V)⊆copySets G (⊤ : SimpleGraph (Fin n)) := by
      intro S hS
      have card := (mem_powersetCard.mp hS).2
      let e : V ≃ S := Fintype.equivOfCardEq (by simpa using card.symm)
      apply (mem_copySets ..).mpr
      refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
      intro x y
      change (e x).val≠(e y).val ↔ x≠y
      exact not_congr (Subtype.val_injective.eq_iff.trans e.injective.eq_iff)
    apply le_antisymm
    · obtain ⟨H,eq⟩ := vertexExtremum_attained G n
      rw [←eq]
      simpa using copies_le_choose G H
    · have h := (card_le_card all).trans (copies_le_vertexExtremum G (⊤ : SimpleGraph (Fin n)))
      simpa only [card_powersetCard,card_univ,Fintype.card_fin] using h
  change limsup (fun n:ℕ=>(vertexExtremum G n:ℝ)/(n.choose (Fintype.card V):ℝ)) atTop=1
  have eq : ∀ᶠ n:ℕ in atTop,(vertexExtremum G n:ℝ)/(n.choose (Fintype.card V):ℝ)=1 := by
    filter_upwards [eventually_ge_atTop (Fintype.card V)] with n hn
    rw [maxCount,div_self (by exact_mod_cast (Nat.choose_pos hn).ne')]
  exact (limsup_congr eq).trans (limsup_const 1)

private abbrev P4 := corona (⊤ : SimpleGraph Bool)

private def p4adj (x y : Bool×Bool) : Bool :=
  ((x.1==y.1) && (x.2!=y.2)) || ((x.1!=y.1) && x.2 && y.2)

private theorem p4adj_iff (x y : Bool×Bool) : P4.Adj x y ↔ p4adj x y=true := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  cases a <;> cases i <;> cases b <;> cases j <;> simp [P4,corona,LocalGraph.matched,LocalGraph.plain,p4adj]

private def flip (b : Bool) (x : Bool×Bool) := (b ^^ x.1,x.2)

private theorem p4rigid (f : Bool×Bool→Bool×Bool) (inj : Function.Injective f)
    (adj : ∀x y,p4adj (f x) (f y)=p4adj x y) : ∀x,f x=flip (f (false,false)).1 x := by
  have all : ∀f : Bool×Bool→Bool×Bool, (∀x y,f x=f y→x=y) →
      (∀x y,p4adj (f x) (f y)=p4adj x y) → ∀x,f x=flip (f (false,false)).1 x := by
    decide +kernel
  exact all f (fun _ _ h=>inj h) adj

theorem corona_edge_aut : aut P4=2 := by
  let refl (b : Bool) : P4 ≃g P4 := {
    toEquiv := {
      toFun := flip b
      invFun := flip b
      left_inv := fun ⟨a,i⟩=>by cases a <;> cases b <;> rfl
      right_inv := fun ⟨a,i⟩=>by cases a <;> cases b <;> rfl }
    map_rel_iff' := by
      rintro ⟨a,i⟩ ⟨c,j⟩
      simp only [p4adj_iff]
      change p4adj (flip b (a,i)) (flip b (c,j))=true ↔ p4adj (a,i) (c,j)=true
      cases b <;> cases a <;> cases c <;> rfl }
  let e : (P4 ≃g P4) ≃ Bool := {
    toFun := fun f=>(f (false,false)).1
    invFun := refl
    left_inv := by
      intro f
      apply RelIso.ext
      intro x
      exact (p4rigid f f.injective (fun u v=>Bool.eq_iff_iff.mpr
        ((p4adj_iff ..).symm.trans (f.map_rel_iff.trans (p4adj_iff ..)))) x).symm
    right_inv := fun b=>by cases b <;> rfl }
  simpa only [aut,Fintype.card_bool] using Fintype.card_congr e

/-- Example 3.1. The corona of one edge is the four-vertex path. -/
theorem example3_1 : edgeInducibility (corona (⊤ : SimpleGraph Bool))=1/4 := by
  have h := theorem3_2 (⊤ : SimpleGraph Bool)
  rw [complete_vertexInducibility,show aut (corona (⊤ : SimpleGraph Bool))=2 from corona_edge_aut] at h
  norm_num at h
  linarith

end
end EdgeInducibility
