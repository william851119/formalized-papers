import SmallVC.Basic
import Mathlib.Combinatorics.SetFamily.Intersecting

namespace SmallVC
open Finset
variable {α : Type*} [DecidableEq α]

private theorem pair_eq {s : Finset α} {a b : α} (size : s.card=2)
    (ha : a∈s) (hb : b∈s) (ne : a≠b) : s={a,b} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [size,ne])

/-- The auxiliary graph in Claim 3.9: a nonempty intersecting family of
pairs is a star or the three edges of a triangle. -/
theorem intersecting_pairs {P : Finset (Finset α)} (pairs : Uniform P 2)
    (meet : (P : Set (Finset α)).Intersecting) (somePair : P.Nonempty) :
    (∃ a, ∀ D∈P, a∈D) ∨ ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      P = {({a,b}:Finset α),{b,c},{a,c}} := by
  classical
  by_cases star : ∃ a, ∀ D∈P, a∈D
  · exact Or.inl star
  push Not at star
  obtain ⟨A,ha⟩ := somePair
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (pairs A ha)
  obtain ⟨B,hB,noA⟩ := star a
  obtain ⟨C,hC,noB⟩ := star b
  have bB : b∈B := by
    obtain ⟨v,hv,vB⟩ := Finset.not_disjoint_iff.mp (meet ha hB)
    simpa [show v=b by simpa [show v≠a from fun h => noA (h ▸ vB)] using hv] using vB
  have aC : a∈C := by
    obtain ⟨v,hv,vC⟩ := Finset.not_disjoint_iff.mp (meet ha hC)
    have eq : v=a := by simpa [show v≠b from fun h => noB (h ▸ vC)] using hv
    exact eq ▸ vC
  obtain ⟨c,cB,cC⟩ := Finset.not_disjoint_iff.mp (meet hB hC)
  have ac : a≠c := fun h => noA (h ▸ cB)
  have bc : b≠c := fun h => noB (h ▸ cC)
  have bShape := pair_eq (pairs B hB) bB cB bc
  have cShape := pair_eq (pairs C hC) aC cC ac
  subst B C
  refine Or.inr ⟨a,b,c,ab,ac,bc,?_⟩
  apply Subset.antisymm _ (insert_subset ha (insert_subset hB (singleton_subset_iff.mpr hC)))
  intro D hD
  have touches {x y : α} (edge : ({x,y}:Finset α) ∈ P) : x∈D ∨ y∈D := by
    obtain ⟨z,hz,zD⟩ := Finset.not_disjoint_iff.mp (meet edge hD)
    rcases (show z=x ∨ z=y by simpa using hz) with rfl|rfl
    · exact Or.inl zD
    · exact Or.inr zD
  have sz := pairs D hD
  simp only [mem_insert,mem_singleton]
  rcases touches ha with da|db
  · rcases touches hB with db|dc
    · exact Or.inl (pair_eq sz da db ab)
    · exact Or.inr (Or.inr (pair_eq sz da dc ac))
  · rcases touches hC with da|dc
    · exact Or.inl (pair_eq sz da db ab)
    · exact Or.inr (Or.inl (pair_eq sz db dc bc))

/-- A nonempty star of pairs uses at least one more vertex than edge. -/
theorem star_pairs_card_lt {P : Finset (Finset α)} (pairs : Uniform P 2)
    (somePair : P.Nonempty) {c : α} (star : ∀ D∈P, c∈D) :
    P.card < (P.biUnion id).card := by
  classical
  let V := P.biUnion id
  have center : c ∈ V := by
    obtain ⟨D,hD⟩ := somePair
    exact mem_biUnion.mpr ⟨D,hD,star D hD⟩
  have map : ∀ D∈P, ∃ a∈V.erase c, D={c,a} := by
    intro D hD
    have one : (D.erase c).card=1 := by rw [card_erase_of_mem (star D hD),pairs D hD]
    obtain ⟨a,ha⟩ := card_eq_one.mp one
    have aMem : a∈D.erase c := ha ▸ mem_singleton_self a
    refine ⟨a,mem_erase.mpr ⟨(mem_erase.mp aMem).1,
      mem_biUnion.mpr ⟨D,hD,(mem_erase.mp aMem).2⟩⟩,?_⟩
    rw [← ha,insert_erase (star D hD)]
  let f (D : Finset α) := if h : D ∈ P then (map D h).choose else c
  have spec {D} (h : D ∈ P) : f D ∈ V.erase c ∧ D={c,f D} := by
    simpa only [f,dif_pos h] using (map D h).choose_spec
  have cap := card_le_card_of_injOn f (fun _ h => (spec h).1) (fun a ha b hb eq =>
    (spec ha).2.trans ((congrArg (fun x => ({c,x}:Finset α)) eq).trans (spec hb).2.symm))
  have := card_erase_add_one center
  change P.card < V.card
  omega

end SmallVC
