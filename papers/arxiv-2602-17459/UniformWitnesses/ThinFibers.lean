import UniformWitnesses.FiberCount
import UniformWitnesses.MissingStar

namespace UniformWitnesses.System
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d s : ℕ} (M : System V d s)

/-- Multiply the source's O(L/n) bound by n to keep the statement in ℕ. -/
def thinFactor (d s z : ℕ) := modelBound d * (2*lossFactor (d+1-z)) * (d+1).choose s

private theorem thin_sum (W : Finset (Finset V)) (x : V) (z : ℕ)
    (witness : W⊆M.witnesses) (size : ∀ B∈W, (insert x B).card=z) (zd : z≤d)
    (core : ∀ B∈W, ∃ A∈(M.model B).cores, x∉A)
    (cap : ∀ B∈W, (M.members B).card ≤ modelBound d*(Fintype.card V)^(d-z))
    (space : 2*(d+1)≤Fintype.card V)
    (large : 2*lossFactor (d+1-z)*(d+1)≤Fintype.card V) :
    (∑ B∈W, (M.members B).card)*Fintype.card V ≤ thinFactor d s z*(star x d\M.F).card := by
  have holes (B) (hb : B∈W) : (Fintype.card V)^(d+1-z) ≤
      2*lossFactor (d+1-z)*((star x d\M.F).filter (B⊆·)).card := by
    obtain ⟨A,hA,ax⟩ := core B hb
    exact missing_through_witness M.F x B A (size B hb) zd
      (((M.model B).small A hA).trans (Nat.sub_le ..))
      (disjoint_left.mpr fun v hv h => (mem_insert.mp h).elim (fun eq => ax (eq ▸ hv))
        (disjoint_left.mp ((M.model B).away A hA) hv))
      (fun X h sub => (M.model B).hits X h sub A hA) space large
  have inc := missing_incidence M.F W x (fun B h => M.witness_card (witness h)) holes
  calc
    _ ≤ (∑ _B∈W, modelBound d*(Fintype.card V)^(d-z))*Fintype.card V :=
      Nat.mul_le_mul_right _ (sum_le_sum cap)
    _ = modelBound d*(W.card*(Fintype.card V)^(d+1-z)) := by
      simp only [sum_const,smul_eq_mul]
      rw [show d+1-z=d-z+1 by omega,pow_succ]
      ring
    _ ≤ _ := (Nat.mul_le_mul_left (modelBound d) inc).trans_eq (by dsimp [thinFactor]; ring)

def throughCenter (x : V) := M.witnesses.filter (x∈·)
def awayLarge (x : V) := M.large.filter (x∉·)
def activeLarge (x : V) := (M.awayLarge x).filter fun B => ((M.members B).filter (x∉·)).Nonempty

theorem claim2_11 (x : V) (sd : s≤d) (space : 2*(d+1)≤Fintype.card V)
    (large : 2*lossFactor (d+1-s)*(d+1)≤Fintype.card V) :
    (∑ B∈M.throughCenter x, (M.members B).card)*Fintype.card V ≤ thinFactor d s s*(star x d\M.F).card := by
  apply M.thin_sum _ x s (filter_subset ..) _ sd _ _ space large
  · intro B h
    rw [insert_eq_of_mem (mem_filter.mp h).2,M.witness_card (mem_filter.mp h).1]
  · intro B h
    obtain ⟨hb,hx⟩ := mem_filter.mp h
    obtain ⟨X,hX,eq⟩ := mem_image.mp hb
    obtain ⟨A,hA,_⟩ := (M.model B).covers X hX eq
    exact ⟨A,hA,fun a => disjoint_left.mp ((M.model B).away A hA) a hx⟩
  · intro B h
    have hc := M.claim2_3 (mem_filter.mp h).1 (by omega) (a:=1)
      (fun _ hA => card_pos.mpr (M.core_nonempty hA))
    simpa only [show d+1-s-1=d-s by omega] using hc

/-- Repaired Claim 2.12. Only members outside the comparison star enter this
sum. Any contributing fiber supplies a model core disjoint from its center. -/
theorem claim2_12_outside (x : V) (sd : s+1≤d) (space : 2*(d+1)≤Fintype.card V)
    (large : 2*lossFactor (d+1-(s+1))*(d+1)≤Fintype.card V) :
    (∑ B∈M.awayLarge x, ((M.members B).filter (x∉·)).card)*Fintype.card V ≤
      thinFactor d s (s+1)*(star x d\M.F).card := by
  let W := M.activeLarge x
  have largeB {B : Finset V} (hb : B∈W) : B∈M.large ∧ x∉B :=
    mem_filter.mp (mem_filter.mp hb).1
  have inc := M.thin_sum W x (s+1) (fun _ hb => (mem_sdiff.mp (largeB hb).1).1)
    (fun _ hb => by rw [card_insert_of_notMem (largeB hb).2,M.witness_card (mem_sdiff.mp (largeB hb).1).1])
    sd (fun B hb => by
      obtain ⟨X,hX⟩ := (mem_filter.mp hb).2
      obtain ⟨member,out⟩ := mem_filter.mp hX
      obtain ⟨_,A,hA,sub⟩ := mem_filter.mp member
      exact ⟨A,hA,fun h => out (sub (mem_union_left _ h))⟩)
    (fun B hb => by
      have h := M.claim2_3 (mem_sdiff.mp (largeB hb).1).1 (by omega) (a:=2)
        (fun _ hA => M.large_core (largeB hb).1 hA)
      simpa only [show d+1-s-2=d-(s+1) by omega] using h) space large
  apply le_trans (Nat.mul_le_mul_right _ ?_) inc
  calc
    _ = ∑ B∈W, ((M.members B).filter (x∉·)).card := by
      dsimp only [W,activeLarge]
      rw [sum_filter]
      apply sum_congr rfl
      intro B _
      split
      · rfl
      · rename_i h
        simp [not_nonempty_iff_eq_empty.mp h]
    _ ≤ _ := sum_le_sum fun _ _ => card_le_card (filter_subset ..)

end
end UniformWitnesses.System
