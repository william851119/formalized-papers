import ColorfulKK.CayleyInsertion
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace ColorfulKK.Cayley
open Finset
open scoped Classical
noncomputable section
variable {A : Type*} [AddCommGroup A] [DecidableEq A] [Fintype A]

def cliques (A : Type*) [AddCommGroup A] [Fintype A] (d : ℕ) : Finset (Finset A) :=
  (univ.powersetCard d).filter Rainbow

omit [DecidableEq A] in
theorem mem_cliques {S : Finset A} {d : ℕ} : S ∈ cliques A d ↔ S.card = d ∧ Rainbow S := by
  simp [cliques, mem_powersetCard]

private theorem extensions_above {S : Finset A} {d : ℕ} (hs : S ∈ cliques A d) :
    (cliques A (d+1)).bipartiteAbove (· ⊆ ·) S =
      (univ.filter (fun u => u ∉ S ∧ Rainbow (insert u S))).image (fun u => insert u S) := by
  ext T
  constructor
  · intro h
    obtain ⟨ht,sub⟩ := mem_filter.mp h
    have size : (T \ S).card = 1 := by
      rw [card_sdiff_of_subset sub,(mem_cliques.mp ht).1,(mem_cliques.mp hs).1]; omega
    obtain ⟨u,e⟩ := card_eq_one.mp size
    have hu := mem_sdiff.mp (show u ∈ T \ S from e ▸ mem_singleton_self _)
    have eq : insert u S = T := by
      rw [←singleton_union,←e,sdiff_union_of_subset sub]
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu.2,eq ▸ (mem_cliques.mp ht).2⟩,eq⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨outside,valid⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_cliques.mpr
      ⟨by rw [card_insert_of_notMem outside,(mem_cliques.mp hs).1],valid⟩,subset_insert _ _⟩

private theorem subcliques_below {T : Finset A} {d : ℕ} (ht : T ∈ cliques A (d+1)) :
    (cliques A d).bipartiteBelow (· ⊆ ·) T = T.powersetCard d := by
  ext S
  simp only [mem_bipartiteBelow,mem_cliques,mem_powersetCard]
  constructor
  · exact fun h => ⟨h.2,h.1.1⟩
  · exact fun h => ⟨⟨h.2,rainbow_mono h.1 (mem_cliques.mp ht).2⟩,h.1⟩

theorem recurrence (two : ∀ x : A, x+x=0) (d : ℕ) (hd : d ≤ 5) :
    (d+1) * (cliques A (d+1)).card =
      (cliques A d).card * (Fintype.card A - (d + d.choose 3)) := by
  have above (S : Finset A) (hs : S ∈ cliques A d) :
      ((cliques A (d+1)).bipartiteAbove (· ⊆ ·) S).card = Fintype.card A - (d + d.choose 3) := by
    rw [extensions_above hs]
    have inj : Set.InjOn (fun u => insert u S) (univ.filter (fun u => u ∉ S ∧ Rainbow (insert u S)) : Finset A) := by
      intro x hx y _ e
      have eq : insert x S = insert y S := e
      have h : x ∈ insert y S := eq ▸ mem_insert_self _ _
      exact (mem_insert.mp h).resolve_right (mem_filter.mp hx).2.1
    obtain ⟨c,v⟩ := mem_cliques.mp hs
    rw [card_image_of_injOn inj,extension_count two v (by omega),c]
  have below (T : Finset A) (ht : T ∈ cliques A (d+1)) :
      ((cliques A d).bipartiteBelow (· ⊆ ·) T).card = d+1 := by
    rw [subcliques_below ht,card_powersetCard,(mem_cliques.mp ht).1,Nat.choose_succ_self_right]
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=cliques A d) (t:=cliques A (d+1)) (· ⊆ ·)
  rw [sum_congr rfl above,sum_congr rfl below] at count
  simpa [Nat.mul_comm] using count.symm

theorem ordered_count (two : ∀ x : A, x+x=0) (d : ℕ) (hd : d ≤ 6) :
    d.factorial * (cliques A d).card =
      ∏ i ∈ range d, (Fintype.card A - (i + i.choose 3)) := by
  induction d with
  | zero =>
    have eq : cliques A 0 = {∅} := by
      ext S
      simp only [mem_cliques,card_eq_zero,mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        refine ⟨rfl,?_⟩
        intro T ht
        obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
        simp [subset_empty.mp sub] at size
    rw [eq]; simp
  | succ d ih =>
    rw [Nat.factorial_succ,prod_range_succ,←ih (by omega)]
    calc
      _ = d.factorial * ((d+1) * (cliques A (d+1)).card) := by ring
      _ = _ := by rw [recurrence two d (by omega)]; ring

end
end ColorfulKK.Cayley
