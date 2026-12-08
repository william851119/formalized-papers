import KKEntropy.Distinct
import KKEntropy.Shadow
import CliquePowers.Basic
import Mathlib.Combinatorics.SetFamily.Shadow

namespace KKEntropy
open Finset
open scoped Classical FinsetFamily
noncomputable section
namespace Distinct
variable {V : Type*} [DecidableEq V]
local notation "F" => system V

def support {k : ℕ} (w : Fin k → V) : Finset V := (bag w).toFinset

theorem tuple_support {d k : ℕ} {w : Fin k → V} {S : Finset V} (hw : w∈(F d).tuples S k) :
    support w⊆S ∧ (support w).card=k := by
  obtain ⟨hin,good⟩ := (F d).mem_tuples.mp hw
  change (bag w).Nodup at good
  refine ⟨?_,(Multiset.toFinset_card_of_nodup good).trans (card_bag w)⟩
  intro x hx
  obtain ⟨i,rfl⟩ := mem_bag.mp (Multiset.mem_toFinset.mp hx)
  exact hin i

theorem blocks_disjoint {d k : ℕ} {A : Finset (Finset V)} (un : ∀ S∈A,S.card=k) :
    (A : Set (Finset V)).PairwiseDisjoint (fun S => (F d).tuples S k) := by
  intro S hs T ht ne
  apply disjoint_left.mpr
  intro w a b
  obtain ⟨sa,sz⟩ := tuple_support a
  exact ne ((eq_of_subset_of_card_le sa (by rw [un _ hs,sz])).symm.trans
    (eq_of_subset_of_card_le (tuple_support b).1 (by rw [un _ ht,sz])))

theorem count_orderings {d k : ℕ} (kd : k≤d) (A : Finset (Finset V)) (un : ∀ S∈A,S.card=k) :
    (A.biUnion fun S => (F d).tuples S k).card=A.card*k.factorial := by
  rw [card_biUnion (blocks_disjoint un)]
  calc
    _ = ∑ _∈A,k.factorial := by
      apply sum_congr rfl
      intro S hs
      rw [(F d).card_tuples (compatible d S) kd,un _ hs]
      simp only [id_eq,← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,Nat.choose_self,mul_one]
    _ = _ := by simp

theorem ordering_shadow (A : Finset (Finset V)) (k : ℕ) (un : ∀ S∈A,S.card=k+1) :
    (F (k+1)).shadow A (Nat.le_succ k) =
      A.shadow.biUnion (fun T => (F (k+1)).tuples T k) := by
  ext w
  constructor
  · intro hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨S,hs,uu⟩ := mem_biUnion.mp hu
    have pr := (F (k+1)).prefix_mem (Nat.le_succ k) uu
    obtain ⟨sub,size⟩ := tuple_support pr
    refine mem_biUnion.mpr ⟨_,mem_shadow_iff_exists_mem_card_add_one.mpr
      ⟨S,hs,sub,(un _ hs).trans (congrArg (·+1) size.symm)⟩,?_⟩
    refine (F (k+1)).mem_tuples.mpr ⟨fun i => Multiset.mem_toFinset.mpr (mem_bag.mpr ⟨i,rfl⟩),
      ((F (k+1)).mem_tuples.mp pr).2⟩
  · intro hw
    obtain ⟨T,ht,ww⟩ := mem_biUnion.mp hw
    obtain ⟨v,hv,hS⟩ := mem_shadow_iff_insert_mem.mp ht
    let u : Fin (k+1) → V := Fin.snoc w v
    have hu : u∈(F (k+1)).tuples (insert v T) (k+1) := by
      obtain ⟨hin,good⟩ := (F (k+1)).mem_tuples.mp ww
      apply (F (k+1)).mem_tuples.mpr
      refine ⟨?_,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [u]
        · simpa [u] using (show w j∈insert v T from mem_insert_of_mem (hin j))
      · change (bag u).Nodup
        rw [show u=Fin.snoc w v from rfl,bag_snoc,Multiset.nodup_cons]
        refine ⟨fun h => hv ?_,good⟩
        obtain ⟨i,rfl⟩ := mem_bag.mp h
        exact hin i
    refine mem_image.mpr ⟨u,mem_biUnion.mpr ⟨_,hS,hu⟩,?_⟩
    funext i
    change Fin.snoc (α:=fun _ : Fin (k+1) => V) w v i.castSucc=w i
    simp

end Distinct

/-- The second proof of Theorem 1.2, by specialization of Theorem 4.4. -/
theorem theorem1_2_from_forbidding {V : Type*} [DecidableEq V] {d : ℕ} (hd : 0<d)
    (A : Finset (Finset V)) (un : ∀ S∈A,S.card=d) (t : ℝ) (ht : (d:ℝ)≤t)
    (count : (A.card : ℝ)=CliquePowers.realChoose t d) :
    CliquePowers.realChoose t (d-1) ≤ (A.shadow.card:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_sub_one]
  let F := Distinct.system V (k+1)
  have size : ((F.family A).card:ℝ)=CliquePowers.falling t (k+1) := by
    rw [Forbidding.family,Distinct.count_orderings le_rfl A un,Nat.cast_mul]
    exact (eq_div_iff (by positivity)).mp count
  have product : 0<CliquePowers.falling t (k+1) := by
    apply prod_pos
    intro i hi
    have lt : (i:ℝ)<((k+1:ℕ):ℝ) := by exact_mod_cast (mem_range.mp hi)
    linarith
  have ne : (F.family A).Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show 0<((F.family A).card:ℝ) by rwa [size])
  have lo : (k:ℝ)≤t := by push_cast at ht; linarith
  have h := F.theorem4_4 A (Nat.zero_lt_succ k) (fun S _ => Distinct.compatible _ S)
    (Distinct.blocks_disjoint un) ne (by simpa using lo) size
  have su : ∀ T∈A.shadow,T.card=k := by
    intro T h
    obtain ⟨S,hS,_,c⟩ := mem_shadow_iff_exists_mem_card_add_one.mp h
    have := un S hS
    omega
  change CliquePowers.falling t k≤((F.shadow A (Nat.le_succ k)).card:ℝ) at h
  rw [Distinct.ordering_shadow A k un,Distinct.count_orderings (Nat.le_succ k) _ su,Nat.cast_mul] at h
  exact (div_le_iff₀ (by positivity)).mpr h

end
end KKEntropy
