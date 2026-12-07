import UniformWitnesses.Basic

namespace UniformWitnesses

open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The least size of a set hitting every member is k. -/
def Piercing (F : Finset (Finset V)) (k : ℕ) : Prop :=
  (∃ T : Finset V, T.card=k ∧ ∀ X∈F, (X∩T).Nonempty) ∧
  ∀ T : Finset V, (∀ X∈F, (X∩T).Nonempty) → k≤T.card

namespace Construction

/-- The tail of each member selects one center that must occur in the member. -/
def family (K : Finset V) (o : Finset V → V) (d : ℕ) :=
  ((univ : Finset V).powersetCard (d+1)).filter fun X => o (X\K)∈X

theorem mem_family {K : Finset V} {o : Finset V → V} {d : ℕ} {X : Finset V} :
    X∈family K o d ↔ X.card=d+1 ∧ o (X\K)∈X := by
  simp [family]

theorem family_uniform (K : Finset V) (o : Finset V → V) (d : ℕ) :
    Uniform (family K o d) (d+1) := fun _ h => (mem_family.mp h).1

private def exchange (K : Finset V) (o : Finset V → V) (z : V) (X : Finset V) :=
  X.map (Equiv.swap z (o (X\K))).toEmbedding

omit [Fintype V] in
private theorem mem_exchange (K : Finset V) (o : Finset V → V) (z v : V) (X : Finset V) :
    v∈exchange K o z X ↔ Equiv.swap z (o (X\K)) v∈X := by
  simp [exchange]

omit [Fintype V] in
private theorem exchange_tail {K : Finset V} {o : Finset V → V} {z : V} (hz : z∈K)
    (ho : ∀ A, o A∈K) (X : Finset V) : exchange K o z X \ K=X\K := by
  ext v
  by_cases h : v∈K
  · simp [h]
  · have vz : v≠z := fun e => h (e ▸ hz)
    have vo : v≠o (X\K) := fun e => h (e ▸ ho _)
    simp [h,mem_exchange,Equiv.swap_apply_of_ne_of_ne vz vo]

omit [Fintype V] in
private theorem exchange_involutive {K : Finset V} {o : Finset V → V} {z : V} (hz : z∈K)
    (ho : ∀ A, o A∈K) (X : Finset V) : exchange K o z (exchange K o z X)=X := by
  ext v
  simp [mem_exchange,exchange_tail hz ho,Equiv.swap_apply_self]

/-- On each tail, swap its chosen center with the fixed center of a full star.
This bijection preserves both the tail and the number of centers. -/
theorem family_card {K : Finset V} (o : Finset V → V) (z : V) (hz : z∈K)
    (ho : ∀ A, o A∈K) (d : ℕ) : (family K o d).card=(Fintype.card V-1).choose d := by
  rw [←SmallVC.Polynomial.fullStar_card z d]
  let e : Finset V ≃ Finset V := ⟨exchange K o z,exchange K o z,
    exchange_involutive hz ho,exchange_involutive hz ho⟩
  apply card_equiv e
  intro X
  change X∈family K o d ↔ exchange K o z X∈SmallVC.Polynomial.fullStar z d
  simp only [mem_family,SmallVC.Polynomial.fullStar,mem_filter,SmallVC.Polynomial.mem_layer,
    mem_exchange,Equiv.swap_apply_left]
  simp [exchange]

/-- The same exchange restricts to each fixed number of centers. -/
theorem family_layer_card {K : Finset V} (o : Finset V → V) (z : V) (hz : z∈K)
    (ho : ∀ A, o A∈K) (d t : ℕ) :
    ((family K o d).filter fun X => (X∩K).card=t).card =
      ((star z d).filter fun X => (X∩K).card=t).card := by
  let e : Finset V ≃ Finset V := ⟨exchange K o z,exchange K o z,
    exchange_involutive hz ho,exchange_involutive hz ho⟩
  apply card_equiv e
  intro X
  have left := card_sdiff_add_card_inter (exchange K o z X) K
  rw [exchange_tail hz ho] at left
  have cardX : (exchange K o z X).card=X.card := by simp [exchange]
  have old := card_sdiff_add_card_inter X K
  have keep : (exchange K o z X∩K).card=(X∩K).card := by omega
  change X∈_ ↔ exchange K o z X∈_
  simp only [mem_filter,mem_family,SmallVC.Polynomial.fullStar,star,SmallVC.Polynomial.mem_layer,
    mem_exchange,Equiv.swap_apply_left,keep,cardX]

theorem centers_hit {K : Finset V} {o : Finset V → V} (ho : ∀ A, o A∈K)
    {d : ℕ} {X : Finset V} (hX : X∈family K o d) : (X∩K).Nonempty :=
  ⟨_,mem_inter.mpr ⟨(mem_family.mp hX).2,ho _⟩⟩

end Construction
end
end UniformWitnesses
