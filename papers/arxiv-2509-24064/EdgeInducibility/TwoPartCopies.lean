import EdgeInducibility.TwoParts

namespace EdgeInducibility.TwoParts
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {L R : Type*} [Fintype L] [Fintype R]

def subIso (c : Bool) (S : Finset L) (T : Finset R) :
    graph c S T ≃g (graph c L R).induce (S.disjSum T : Set (L ⊕ R)) where
  toFun
    | .inl a => ⟨.inl a.val,by simp [a.prop]⟩
    | .inr b => ⟨.inr b.val,by simp [b.prop]⟩
  invFun
    | ⟨.inl a,h⟩ => .inl ⟨a,by simpa using h⟩
    | ⟨.inr b,h⟩ => .inr ⟨b,by simpa using h⟩
  left_inv := by rintro (a|b) <;> rfl
  right_inv := by rintro ⟨(a|b),h⟩ <;> rfl
  map_rel_iff' := by
    rintro (a|a) (b|b)
    · change (c=true ∧ a.val≠b.val) ↔ c=true ∧ a≠b
      simp
    all_goals rfl

theorem select_copy (c : Bool) (S : Finset L) (T : Finset R) {a b : ℕ} (l : S.card=a) (r : T.card=b) :
    S.disjSum T ∈ copySets (graph c (Fin a) (Fin b)) (graph c L R) := by
  let f : Fin a ≃ S := Fintype.equivOfCardEq (by simpa using l.symm)
  let g : Fin b ≃ T := Fintype.equivOfCardEq (by simpa using r.symm)
  exact (mem_copySets ..).mpr ⟨(iso c f g).trans (subIso c S T)⟩

theorem copies_lower (c : Bool) (a b : ℕ) :
    (Fintype.card L).choose a*(Fintype.card R).choose b ≤
      copies (graph c (Fin a) (Fin b)) (graph c L R) := by
  let source := ((univ : Finset L).powersetCard a) ×ˢ ((univ : Finset R).powersetCard b)
  let f (p : source) : copySets (graph c (Fin a) (Fin b)) (graph c L R) :=
    ⟨p.val.1.disjSum p.val.2,select_copy c _ _ (mem_powersetCard.mp (mem_product.mp p.prop).1).2
      (mem_powersetCard.mp (mem_product.mp p.prop).2).2⟩
  have inj : Function.Injective f := by
    intro p q e
    have eq := disjSum_inj.mp (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext eq.1 eq.2)
  simpa only [copies,Fintype.card_coe,source,card_product,card_powersetCard,card_univ] using
    Fintype.card_le_of_injective f inj

theorem no_isolates (c : Bool) (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    ∀v,∃w,(graph c (Fin a) (Fin b)).Adj v w := by
  rintro (x|y)
  · exact ⟨.inr ⟨0,hb⟩,True.intro⟩
  · exact ⟨.inl ⟨0,ha⟩,True.intro⟩

theorem host_lower (c : Bool) {a b : ℕ} (ha : 0<a) (hb : 0<b) (s t : ℕ) :
    s.choose a*t.choose b ≤ edgeExtremum (graph c (Fin a) (Fin b)) (s*t+(if c then s.choose 2 else 0)) := by
  have h := (copies_lower (L:=Fin s) (R:=Fin t) c a b).trans
    (copies_le_edgeExtremum _ _ (no_isolates c a b ha hb))
  simpa [edges] using h

end
end EdgeInducibility.TwoParts
