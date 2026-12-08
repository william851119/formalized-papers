import KKEntropy.FlatCountsLimit
import Mathlib.Topology.Sequences

namespace KKEntropy.Questions.FlatCounts
open Finset Function Module Filter Set
open scoped Classical Topology
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [DecidableEq P] [Fintype L]
    (pick : P→Fin 3→L) (dim : L→ℕ) (x : ∀ l,sites pick l→Fin (dim l)→K) (tag : P→ℕ)

def normalized (n : ℕ) (a : P→ℤ) (p : P) (i : Fin 3) : ℝ :=
  (counts pick dim x tag (n+1) a p i:ℝ)/capacity n (dim (pick p i))

def Fits (b : P→Fin 3→ℝ) : Prop :=
  ∀ G : Finset L,(∑ p,∑i, if pick p i∈G then b p i else 0) ≤ G.card

private theorem fits_normalized (distinct : ∀p,Injective (pick p)) (label : Injective tag)
    (n : ℕ) (a : P→ℤ) : Fits pick (normalized pick dim x tag n a) := by
  intro G
  let localWeight (l : L) (q : sites pick l) : ℝ :=
    if l∈G then (Jets.assigned (x l) (fun q => tag q.val) (fun q => a q.val) (n+1) q:ℝ)/capacity n (dim l) else 0
  change (∑ p,∑ i,localWeight (pick p i) (site pick p i))≤_
  rw [sum_sites pick distinct]
  have bound (l : L) : (∑ q,localWeight l q) ≤ if l∈G then (1:ℝ) else 0 := by
    by_cases yes : l∈G
    · rw [if_pos yes]
      rcases isEmpty_or_nonempty (sites pick l) with h|h
      · simp
      simp only [localWeight,if_pos yes,div_eq_mul_inv,←sum_mul,←Nat.cast_sum]
      rw [Jets.assigned_total (x l) (fun y => tag y.val) (label.comp Subtype.val_injective)]
      exact (mul_inv_le_one ..)
    · simp [localWeight,yes]
  apply (sum_le_sum (s:=univ) (fun l _ => bound l)).trans_eq
  simp

private theorem finite_joint (distinct : ∀p,Injective (pick p)) (conn : Connected pick)
    (injective : ∀l,Injective (x l)) (label : Injective tag) (D : Fin 3→ℕ)
    (dims : ∀p i,dim (pick p i)=D i) (r n : ℕ)
    (global : ∀ a : P→ℤ, (n+1+r).choose r≤∑p,Balance.mass (counts pick dim x tag (n+1)) a p) :
    ∃a : P→ℤ, ∀p, jointScale D (Fintype.card P) r n ≤
      (Fintype.card P:ℝ)*∏i,normalized pick dim x tag n a p i := by
  obtain ⟨a,balance⟩ := balanced_counts pick dim x tag distinct conn injective label D dims n
  refine ⟨a,fun p => ?_⟩
  let J := Fintype.card P
  let W := Balance.mass (counts pick dim x tag (n+1)) a
  have row := (global a).trans (sum_le_sum (s:=univ) (fun q _ => balance p q))
  simp only [sum_const,card_univ,nsmul_eq_mul] at row
  change (n+1+r).choose r ≤ J*(W p+J*variation D J n) at row
  have dom : 0<(∏ i,(capacity n (D i):ℝ)) := prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.choose_pos (by omega : D i≤n+1+D i)))
  unfold jointScale
  simp only [normalized,dims,prod_div_distrib,←Nat.cast_prod]
  rw [mul_div_assoc',div_le_div_iff_of_pos_right (by simpa only [Nat.cast_prod] using dom)]
  have bound := (Nat.cast_le (α:=ℝ)).mpr row
  push_cast at bound
  change _≤(J:ℝ)*(W p:ℝ)
  nlinarith only [bound]

/-- The normalized allocation supplied by the plane and line jet counts on
a connected configuration. The required ambient dimension estimate is the
global mixed-direction spanning lemma. -/
theorem exists_normalized (distinct : ∀p,Injective (pick p)) (conn : Connected pick)
    (injective : ∀l,Injective (x l)) (label : Injective tag) (D : Fin 3→ℕ)
    (dims : ∀p i,dim (pick p i)=D i) (r : ℕ) (total : D 0+D 1+D 2=r)
    (global : ∀ (n : ℕ) (a : P→ℤ),(n+r).choose r≤∑p,Balance.mass (counts pick dim x tag n) a p) :
    ∃b : P→Fin 3→ℝ, (∀p i,0≤b p i) ∧ Fits pick b ∧
      ∀p, ((∏i,(D i).factorial:ℕ):ℝ)/(r.factorial:ℝ)≤(Fintype.card P:ℝ)*∏i,b p i := by
  choose a jointBound using fun n => finite_joint pick dim x tag distinct conn injective label D dims r n (global (n+1))
  let seq (n : ℕ) (pi : P×Fin 3) := normalized pick dim x tag n (a n) pi.1 pi.2
  have inBox (n) : seq n∈Set.Icc 0 1 := by
    constructor
    · intro pi; dsimp [seq,normalized]; positivity
    · intro ⟨p,i⟩
      change ((counts pick dim x tag (n+1) (a n) p i):ℝ)/_≤1
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      exact_mod_cast count_le pick dim x tag label (n+1) (a n) p i
  obtain ⟨z,hz,φ,strict,lim⟩ := isCompact_Icc.tendsto_subseq inBox
  have each (p : P) (i : Fin 3) : Tendsto (fun t => seq (φ t) (p,i)) atTop (𝓝 (z (p,i))) :=
    tendsto_pi_nhds.mp lim (p,i)
  refine ⟨fun p i => z (p,i),fun p i => hz.1 (p,i),?_,?_⟩
  · intro G
    have cv := tendsto_finsetSum (univ : Finset P) (fun p _ => tendsto_finsetSum (univ : Finset (Fin 3))
      (fun i _ => (show Tendsto (fun t => if pick p i∈G then seq (φ t) (p,i) else 0) atTop
          (𝓝 (if pick p i∈G then z (p,i) else 0)) from by
        by_cases yes : pick p i∈G
        · simpa [yes] using each p i
        · simp [yes])))
    exact le_of_tendsto cv (Eventually.of_forall (fun t => fits_normalized pick dim x tag distinct label _ _ G))
  · intro p
    apply le_of_tendsto_of_tendsto' ((jointScale_limit D (Fintype.card P) r total).comp strict.tendsto_atTop)
      ((tendsto_finsetProd univ (fun i _ => each p i)).const_mul (Fintype.card P:ℝ))
    exact fun t => jointBound (φ t) p

end
end KKEntropy.Questions.FlatCounts
