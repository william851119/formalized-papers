import ColorfulKK.CayleyExtensions

namespace ColorfulKK.Cayley
open Finset
open scoped Classical
noncomputable section
variable {A : Type*} [AddCommGroup A] [DecidableEq A]

omit [DecidableEq A] in
theorem rainbow_mono {S T : Finset A} (sub : S ⊆ T) (h : Rainbow T) : Rainbow S :=
  fun _ hx _ hy eq => h (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hx).1.trans sub,
    (mem_powersetCard.mp hx).2⟩) (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hy).1.trans sub,
    (mem_powersetCard.mp hy).2⟩) eq

omit [AddCommGroup A] in
private theorem split_edge {u : A} {E S : Finset A} (he : E ∈ (insert u S).powersetCard 2) :
    E ∈ S.powersetCard 2 ∨ ∃ x ∈ S, x ≠ u ∧ E = {u,x} := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp he
  by_cases hu : u ∈ E
  · obtain ⟨x,hx⟩ := card_eq_one.mp (by rw [card_erase_of_mem hu,card] : (E.erase u).card = 1)
    have xe : x ∈ E.erase u := hx ▸ mem_singleton_self _
    obtain ⟨xu,xE⟩ := mem_erase.mp xe
    exact Or.inr ⟨x,(mem_insert.mp (sub xE)).resolve_left xu,xu,
      (insert_erase hu).symm.trans (congrArg (insert u) hx)⟩
  · exact Or.inl (mem_powersetCard.mpr ⟨fun x hx =>
      (mem_insert.mp (sub hx)).resolve_left (fun eq => hu (eq ▸ hx)),card⟩)

private theorem old_vs_new (two : ∀ x : A, x+x=0) {S : Finset A} {u x : A}
    (outside : u ∉ S) (safe : u ∉ (S.powersetCard 3).image shade) (hx : x ∈ S)
    {E : Finset A} (he : E ∈ S.powersetCard 2) : shade E ≠ shade {u,x} := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp he
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp card
  have aS := sub (mem_insert_self a {b})
  have bS := sub (mem_insert_of_mem (mem_singleton_self b))
  have ux : u ≠ x := fun e => outside (e ▸ hx)
  intro e
  simp only [shade,sum_pair ab,sum_pair ux] at e
  have xa : x ≠ a := by rintro rfl; rw [add_comm u x] at e; exact outside (add_left_cancel e ▸ bS)
  have xb : x ≠ b := by rintro rfl; exact outside (add_right_cancel e ▸ aS)
  apply safe
  refine mem_image.mpr ⟨{x,a,b},mem_powersetCard.mpr
    ⟨insert_subset hx (insert_subset aS (singleton_subset_iff.mpr bS)),
      card_triple_eq_three_iff.mpr ⟨xa,xb,ab⟩⟩,?_⟩
  rw [shade,sum_insert (by simp [xa,xb]),sum_pair ab,e]
  calc
    x + (u+x) = u + (x+x) := by abel
    _ = u := by rw [two,add_zero]

theorem insert_safe (two : ∀ x : A, x+x=0) {S : Finset A} (h : Rainbow S) {u : A}
    (outside : u ∉ S) : Rainbow (insert u S) ↔ u ∉ (S.powersetCard 3).image shade := by
  constructor
  · intro full hu
    have bad := disjoint_left.mp (triples_avoid two full) (mem_insert_self u S)
    apply bad
    obtain ⟨T,hT,eq⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨T,mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hT).1.trans (subset_insert u S),(mem_powersetCard.mp hT).2⟩,eq⟩
  · intro safe E hE F hF eq
    rcases split_edge hE with old|⟨x,hx,xu,rfl⟩ <;> rcases split_edge hF with old'|⟨y,hy,yu,rfl⟩
    · exact h old old' eq
    · exact False.elim (old_vs_new two outside safe hy old eq)
    · exact False.elim (old_vs_new two outside safe hx old' eq.symm)
    · simp only [shade,sum_pair xu.symm,sum_pair yu.symm,add_right_inj] at eq
      rw [eq]

theorem extension_count [Fintype A] (two : ∀ x : A, x+x=0) {S : Finset A}
    (h : Rainbow S) (hs : S.card ≤ 5) :
    (univ.filter (fun u => u ∉ S ∧ Rainbow (insert u S))).card =
      Fintype.card A - (S.card + S.card.choose 3) := by
  have eq : univ.filter (fun u => u ∉ S ∧ Rainbow (insert u S)) =
      univ \ (S ∪ (S.powersetCard 3).image shade) := by
    ext u
    by_cases hu : u ∈ S
    · simp [hu]
    · simp [hu,insert_safe two h hu]
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,forbidden_card two h hs]

end
end ColorfulKK.Cayley
