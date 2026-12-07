import UniformWitnesses.Basic
import SmallVC.UpperStability
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace UniformWitnesses
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def extensions (S : Finset V) (k : ℕ) :=
  ((univ : Finset V).powersetCard k).filter (S⊆·)

private theorem extensions_card (S : Finset V) (k : ℕ) (h : S.card≤k) :
    (extensions S k).card = (Fintype.card V-S.card).choose (k-S.card) := by
  simpa [extensions] using card_filter_powersetCard_subset S univ k (subset_univ _) h

/-- A core disjoint from S restricts the present extensions to those containing
at least one further point. This uses the hitting property of *every* core. -/
private theorem present_extensions (S A : Finset V) (F : Finset (Finset V)) (k : ℕ)
    (hs : S.card<k) (disj : Disjoint A S)
    (hit : ∀ X∈F, S⊆X → (A∩X).Nonempty) :
    ((extensions S k)∩F).card ≤ A.card*(Fintype.card V)^(k-S.card-1) := by
  let choices (v : V) := extensions (insert v S) k
  have sub : extensions S k∩F ⊆ A.biUnion choices := by
    intro X hX
    obtain ⟨ex,member⟩ := mem_inter.mp hX
    obtain ⟨layer,contains⟩ := mem_filter.mp ex
    obtain ⟨v,hv⟩ := hit X member contains
    obtain ⟨inA,inX⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v,inA,mem_filter.mpr ⟨layer,insert_subset inX contains⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le).trans ?_)
  calc
    _ ≤ ∑ _∈A, (Fintype.card V)^(k-S.card-1) := by
      apply sum_le_sum
      intro v hv
      have fresh : v∉S := disjoint_left.mp disj hv
      have size := card_insert_of_notMem fresh
      dsimp only [choices]
      rw [extensions_card _ _ (by rw [size]; omega),size]
      exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
    _ = _ := by simp

def lossFactor (k : ℕ) : ℕ := 2^k*k.factorial

/-- The loss of a whole power of n in the present extensions ensures that
many star members through B are missing. Quantitative form of Claims 2.11–2.12. -/
theorem missing_through_witness {d z : ℕ} (F : Finset (Finset V)) (x : V) (B A : Finset V)
    (sz : (insert x B).card=z) (zd : z≤d) (ac : A.card≤d+1)
    (disj : Disjoint A (insert x B)) (hit : ∀ X∈F, B⊆X → (A∩X).Nonempty)
    (space : 2*(d+1)≤Fintype.card V)
    (large : 2*lossFactor (d+1-z)*(d+1)≤Fintype.card V) :
    (Fintype.card V)^(d+1-z) ≤ 2*lossFactor (d+1-z)*((star x d\F).filter (B⊆·)).card := by
  let S := insert x B
  let E := extensions S (d+1)
  have size : S.card=z := sz
  have all : E.card=(Fintype.card V-z).choose (d+1-z) := by
    dsimp only [E]
    rw [extensions_card _ _ (by omega),size]
  have misses : E\F=(star x d\F).filter (B⊆·) := by
    ext X
    simp only [E,extensions,mem_sdiff,mem_filter,mem_powersetCard_univ,star,
      SmallVC.Polynomial.fullStar, SmallVC.Polynomial.mem_layer,S,insert_subset_iff]
    tauto
  have lower := SmallVC.pow_le_scaled_choose (n:=Fintype.card V) (t:=2) (m:=Fintype.card V-z)
    (k:=d+1-z) (by omega)
  change (Fintype.card V)^(d+1-z) ≤ lossFactor (d+1-z)*_ at lower
  rw [←all] at lower
  have present := present_extensions S A F (d+1) (by omega) disj
    (fun X h hS => hit X h ((subset_insert ..).trans hS))
  rw [size,show d+1-z-1=d-z by omega] at present
  have cap : 2*lossFactor (d+1-z)*(E∩F).card ≤ (Fintype.card V)^(d+1-z) := by
    calc
      _ ≤ 2*lossFactor (d+1-z)*((d+1)*(Fintype.card V)^(d-z)) :=
        Nat.mul_le_mul_left _ (present.trans (Nat.mul_le_mul_right _ ac))
      _ = (2*lossFactor (d+1-z)*(d+1))*(Fintype.card V)^(d-z) := by ring
      _ ≤ (Fintype.card V)*(Fintype.card V)^(d-z) := Nat.mul_le_mul_right _ large
      _ = _ := by rw [←pow_succ',show d-z+1=d+1-z by omega]
  have parts := card_inter_add_card_sdiff E F
  rw [←misses]
  rw [← parts,Nat.mul_add] at lower
  nlinarith only [lower,cap]

/-- Sum the missing-extension lower bounds over all witnesses. Each missing
star member contains at most choose(d+1,s) distinct s-witnesses. -/
theorem missing_incidence {d s k C : ℕ} (F W : Finset (Finset V)) (x : V)
    (size : ∀ B∈W,B.card=s)
    (lower : ∀ B∈W, (Fintype.card V)^k ≤ C*((star x d\F).filter (B⊆·)).card) :
    W.card*(Fintype.card V)^k ≤ C*(star x d\F).card*((d+1).choose s) := by
  let missing := star x d\F
  let rel (B X : Finset V) := B⊆X
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=W) (t:=missing) rel
  calc
    _ = ∑ _∈W, (Fintype.card V)^k := by simp
    _ ≤ ∑ B∈W, C*(missing.bipartiteAbove rel B).card := sum_le_sum lower
    _ = C*∑ X∈missing, (W.bipartiteBelow rel X).card := by rw [←mul_sum,h]
    _ ≤ C*∑ _∈missing, (d+1).choose s := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro X hX
      have sz : X.card=d+1 := SmallVC.Polynomial.mem_layer.mp (mem_filter.mp (mem_sdiff.mp hX).1).1
      rw [←sz,←card_powersetCard]
      exact card_le_card fun B hb => mem_powersetCard.mpr ⟨(mem_filter.mp hb).2,size B (mem_filter.mp hb).1⟩
    _ = _ := by simp [missing,Nat.mul_assoc]

end
end UniformWitnesses
