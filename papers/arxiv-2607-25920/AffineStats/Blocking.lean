import AffineStats.Cosets
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The binary Bose–Burton blocking-set bound in §2.2. -/

namespace AffineStats

open Module Function

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

private theorem missing_coset (D : Set V) (U : Submodule (ZMod 2) V)
    (small : D.ncard + 1 < Nat.card (V ⧸ U)) :
    ∃ q : V ⧸ U, q ≠ 0 ∧ ∀ v ∈ D, U.mkQ v ≠ q := by
  classical
  by_contra! hits
  let f : Option D → V ⧸ U := fun o => o.elim 0 (fun v => U.mkQ v)
  have onto : Surjective f := by
    intro q
    by_cases hq : q = 0
    · exact ⟨none, hq.symm⟩
    · obtain ⟨v,hv,h⟩ := hits q hq
      exact ⟨some ⟨v,hv⟩, h⟩
  letI : Fintype D := Fintype.ofFinite _
  have bound := Nat.card_le_card_of_surjective f onto
  have size : Nat.card (Option D) = D.ncard + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  omega

/-- A projective point is represented by its unique nonzero binary vector.
Every (r+1)-dimensional vector subspace contains a point of the blocking set.
This is the Bose--Burton bound of §2.2, including the case of a vacuous
blocking condition when the ambient dimension is at most r. -/
theorem bose_burton (D : Set V) (hzero : 0 ∉ D) (r : ℕ)
    (blocks : ∀ U : Submodule (ZMod 2) V, finrank (ZMod 2) U = r+1 → ∃ x ∈ D, x ∈ U) :
    2 ^ (finrank (ZMod 2) V - r) - 1 ≤ D.ncard := by
  classical
  by_contra! small
  have grow : ∀ j ≤ r+1, ∃ U : Submodule (ZMod 2) V, finrank (ZMod 2) U = j ∧
      (∀ x ∈ U, x ∉ D) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⊥, finrank_bot _ _, ?_⟩
      intro x hx
      simpa [show x = 0 from (Submodule.mem_bot _).mp hx] using hzero
    | succ j ih =>
      intro hj
      obtain ⟨U,dim,avoid⟩ := ih (by omega)
      have hcos := card_cosets (⟨U,dim⟩ : Plane V j)
      have hpow : 2^(finrank (ZMod 2) V-r) ≤ 2^(finrank (ZMod 2) V-j) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨q,hnz,miss⟩ := missing_coset D U (by change Nat.card (V ⧸ U) = _ at hcos; omega)
      let v := q.out
      have hvq : U.mkQ v = q := Submodule.Quotient.mk_out q
      have hv : v ∉ U := fun h => hnz (hvq.symm.trans ((Submodule.Quotient.mk_eq_zero U).mpr h))
      have v_ne : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
      let L := Submodule.span (ZMod 2) {v}
      have dis : Disjoint U L := Submodule.disjoint_span_singleton_of_notMem hv
      have hdim := U.finrank_sup_add_finrank_inf_eq L
      rw [dis.eq_bot, finrank_bot, add_zero, dim, finrank_span_singleton v_ne] at hdim
      refine ⟨U ⊔ L, hdim, ?_⟩
      intro z hz hzD
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
      · exact avoid a ha (by simpa using hzD)
      · have haz : U.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero U).mpr ha
        exact miss _ hzD (by simp only [one_smul, map_add, haz, hvq, zero_add])
  obtain ⟨U,dim,avoid⟩ := grow (r+1) le_rfl
  obtain ⟨x,hD,hU⟩ := blocks U dim
  exact avoid x hU hD

end AffineStats
