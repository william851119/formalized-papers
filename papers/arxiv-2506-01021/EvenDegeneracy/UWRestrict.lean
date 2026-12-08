import EvenDegeneracy.UWLayering

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s N Q : ℕ}

omit [Fintype V] in
theorem within_card (S : Finset V) : (potentialWithin S).card=S.card.choose 2 := by
  rw [←card_powersetCard]
  apply Finset.card_bij (fun e _=>e.val.toFinset)
  · intro e he
    obtain ⟨u,hu,w,hw,eq⟩ := (mem_between ..).mp he
    refine mem_powersetCard.mpr ⟨?_,Sym2.card_toFinset_of_not_isDiag _ e.property⟩
    rw [eq,Sym2.toFinset_mk_eq]
    exact insert_subset hu (singleton_subset_iff.mpr hw)
  · intro a _ b _ eq
    exact Subtype.ext (Sym2.ext (fun v=>by simpa using Finset.ext_iff.mp eq v))
  · intro T ht
    obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
    obtain ⟨u,w,ne,rfl⟩ := Finset.card_eq_two.mp size
    exact ⟨pair u w ne,(mem_between ..).mpr ⟨u,sub (by simp),w,sub (by simp),rfl⟩,Sym2.toFinset_mk_eq⟩

omit [Fintype V] in
theorem pair_between_iff (e : Pair V) {v w : V} (eq : e.val=s(v,w)) (A B : Finset V) :
    e∈between A B ↔ (v∈A ∧ w∈B) ∨ (w∈A ∧ v∈B) := by
  rw [mem_between]
  constructor
  · rintro ⟨a,ha,b,hb,hab⟩
    rcases Sym2.eq_iff.mp (eq.symm.trans hab) with h|h
    · exact Or.inl ⟨h.1.symm ▸ ha,h.2.symm ▸ hb⟩
    · exact Or.inr ⟨h.2.symm ▸ ha,h.1.symm ▸ hb⟩
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · exact ⟨v,ha,w,hb,eq⟩
    · exact ⟨w,ha,v,hb,eq.trans Sym2.eq_swap⟩

namespace Grid
variable (D : Grid V s N Q)

omit [Fintype V] in
theorem eta_eq : D.eta=min (min s D.reserve.card) (D.reserve.card.choose 2) := by
  simp [eta,within_card]

theorem pair_sigma (e : Pair V) {v w : V} (eq : e.val=s(v,w)) :
    e∈D.sigma ↔ (v∈D.W ∧ w∈D.W) ∨ (v∉D.W ∧ w∈D.reserve) ∨ (w∉D.W ∧ v∈D.reserve) := by
  rw [sigma,mem_union,potentialWithin,pair_between_iff e eq,pair_between_iff e eq]
  simp only [mem_sdiff,mem_univ,true_and]
  tauto

theorem restricted_helper {v : V} (hv : v∈D.W) (off : v∉D.reserve) (S : Finset V) :
    star v S ∩ D.sigma = star v (S∩D.W) := by
  ext e
  rw [mem_inter,mem_star,mem_star]
  constructor
  · rintro ⟨⟨w,hw,eq⟩,hs⟩
    exact ⟨w,mem_inter.mpr ⟨hw,by simpa [hv,off] using (D.pair_sigma e eq).mp hs⟩,eq⟩
  · rintro ⟨w,hw,eq⟩
    exact ⟨⟨w,(mem_inter.mp hw).1,eq⟩,(D.pair_sigma e eq).mpr (Or.inl ⟨hv,(mem_inter.mp hw).2⟩)⟩

theorem restricted_principal {v : V} (hv : v∉D.W) (S : Finset V) (reserve : D.reserve⊆S) :
    star v S ∩ D.sigma = star v D.reserve := by
  ext e
  rw [mem_inter,mem_star,mem_star]
  have off : v∉D.reserve := fun h=>hv (D.reserve_sub h)
  constructor
  · rintro ⟨⟨w,_,eq⟩,hs⟩
    exact ⟨w,by simpa [hv,off] using (D.pair_sigma e eq).mp hs,eq⟩
  · rintro ⟨w,hw,eq⟩
    exact ⟨⟨w,reserve hw,eq⟩,(D.pair_sigma e eq).mpr (Or.inr (Or.inl ⟨hv,hw⟩))⟩

def actualRow (P : Finset V) (principal : P→Finset V) (live : D.Key→Finset V) :
    D.Index P → Finset (Pair V)
  | none => univ
  | some (.inl u) => star u.val (principal u)
  | some (.inr k) => star (D.center k) (live k)

theorem actual_restriction (P : Finset V) (disj : Disjoint P D.W)
    (principal : P→Finset V) (live : D.Key→Finset V)
    (reserve : ∀u,D.reserve⊆principal u) (aux : ∀k,live k ∩ D.W = D.alive (D.start k))
    (i : D.Index P) : D.actualRow P principal live i ∩ D.sigma=D.sourceRow P i := by
  obtain _|(u|k) := i
  · simp [actualRow,sourceRow]
  · exact D.restricted_principal (disjoint_left.mp disj u.property) _ (reserve _)
  · exact (D.restricted_helper k.property.1 (D.center_not_reserve k) _).trans (congrArg _ (aux k))

end Grid
end
end EvenDegeneracy.UW
