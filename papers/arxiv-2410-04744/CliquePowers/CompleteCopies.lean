import CliquePowers.Basic

namespace CliquePowers

open Finset
noncomputable section

/-- A union of q vertex-disjoint copies of the complete graph on u vertices. -/
def completeCopies (q u : ℕ) : SimpleGraph (Fin q × Fin u) where
  Adj v w := v.1 = w.1 ∧ v ≠ w
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (q u : ℕ) : DecidableRel (completeCopies q u).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def part {q : ℕ} (u : ℕ) (i : Fin q) : Finset (Fin q × Fin u) :=
  univ.map ⟨Prod.mk i,fun _ _ he => congrArg Prod.snd he⟩

@[simp] theorem mem_part {q u : ℕ} {i : Fin q} {v : Fin q × Fin u} :
    v ∈ part u i ↔ i = v.1 := by
  rcases v with ⟨a,b⟩
  simp [part]

@[simp] theorem card_part {q : ℕ} (u : ℕ) (i : Fin q) :
    (part u i).card = u := by simp [part]

theorem completeCopies_degree (q u : ℕ) (v : Fin q × Fin u) :
    (completeCopies q u).degree v = u-1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have he : (completeCopies q u).neighborFinset v = (part u v.1).erase v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_part]
    change (v.1=w.1 ∧ v≠w) ↔ (w≠v ∧ v.1=w.1)
    grind
  rw [he, card_erase_of_mem (mem_part.mpr rfl),card_part]

theorem completeCopies_degreePower (q u : ℕ) (p : ℝ) :
    degreePower (completeCopies q u) p = (q:ℝ)*u*((u-1:ℕ):ℝ)^p := by
  simp [degreePower, completeCopies_degree, mul_assoc]

theorem completeCopies_cliqueFinset (q u t : ℕ) (ht : 0<t) :
    (completeCopies q u).cliqueFinset t = univ.biUnion fun i : Fin q => (part u i).powersetCard t := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff, mem_biUnion]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := card_pos.mp (h.card_eq ▸ ht)
    refine ⟨v.1,mem_univ _,mem_powersetCard.mpr ⟨?_,h.card_eq⟩⟩
    intro w hw
    by_cases eq : v=w
    · exact mem_part.mpr (congrArg Prod.fst eq)
    · exact mem_part.mpr (h.isClique hv hw eq).1
  · rintro ⟨i,_,hi⟩
    obtain ⟨hs,hts⟩ := mem_powersetCard.mp hi
    refine ⟨?_,hts⟩
    intro v hv w hw hne
    exact ⟨(mem_part.mp (hs hv)).symm.trans (mem_part.mp (hs hw)),hne⟩

theorem completeCopies_cliqueCount (q u t : ℕ) (ht : 0<t) :
    cliqueCount (completeCopies q u) t = q*(u.choose t) := by
  have hd : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint (fun i => (part u i).powersetCard t) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro s hi hj
    obtain ⟨hsi,hcard⟩ := mem_powersetCard.mp hi
    obtain ⟨v,hv⟩ := card_pos.mp (hcard ▸ ht)
    exact hij ((mem_part.mp (hsi hv)).trans (mem_part.mp ((mem_powersetCard.mp hj).1 hv)).symm)
  change ((completeCopies q u).cliqueFinset t).card = _
  rw [completeCopies_cliqueFinset _ _ _ ht, card_biUnion hd]
  simp [card_powersetCard]

end
end CliquePowers
