import KKEntropy.Boundary
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace KKEntropy

open Finset

namespace Forbidding

variable {V : Type*} [DecidableEq V] {d : ℕ} {c : ℕ → ℕ} (F : Forbidding V d c)

/-- Definition 4.1 on a subset of an arbitrary ambient set. -/
def CompatibleSet (S : Set V) : Prop :=
  ∀ A : Multiset V, A.card < d → F.good A → (∀ x ∈ A, x ∈ S) → (F.bad A : Set V) ⊆ S

@[simp] theorem compatibleSet_coe (S : Finset V) :
    F.CompatibleSet (S : Set V) ↔ F.Compatible S := Iff.rfl

def tupleSet (S : Set V) (k : ℕ) : Set (Fin k → V) :=
  {w | (∀ i, w i ∈ S) ∧ F.good (bag w)}

theorem tupleSet_perm {S : Set V} {k : ℕ} {w : Fin k → V} (hw : w ∈ F.tupleSet S k)
    (σ : Equiv.Perm (Fin k)) : w ∘ σ ∈ F.tupleSet S k :=
  ⟨fun i => hw.1 (σ i), (bag_perm w σ).symm ▸ hw.2⟩

@[simp] theorem tupleSet_coe (S : Finset V) (k : ℕ) :
    F.tupleSet (S : Set V) k = (F.tuples S k : Set (Fin k → V)) := by
  ext w
  exact F.mem_tuples.symm

def suffixSet (S : Set V) (A : Multiset V) (k : ℕ) : Set (Fin k → V) :=
  {w | (∀ i, w i ∈ S) ∧ F.good (A + bag w)}

/-- An infinite block admits a good suffix avoiding any prescribed finite alphabet. -/
private theorem exists_good_away {S : Set V} (infinite : S.Infinite) (T : Finset V)
    (A : Multiset V) (hA : F.good A) (k : ℕ) (hk : A.card + k ≤ d) :
    ∃ w ∈ F.suffixSet S A k, ∀ i, w i ∉ T := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, ⟨fun i => i.elim0, by simpa using hA⟩, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨w, ⟨inside, good⟩, away⟩ := ih (by omega)
    let blocked := T ∪ F.bad (A + bag w)
    obtain ⟨x, xs, free⟩ := infinite.exists_notMem_finite blocked.finite_toSet
    have unblocked : x ∉ T ∧ x ∉ F.bad (A + bag w) := by
      simpa [blocked] using free
    have next : F.good (x ::ₘ (A + bag w)) := by
      by_contra bad
      exact unblocked.2 ((F.mem_bad (by rw [Multiset.card_add, card_bag]; omega) good).2 bad)
    refine ⟨Fin.cons x w, ⟨?_, by rwa [bag_cons, Multiset.add_cons]⟩, ?_⟩
    · exact Fin.forall_fin_succ.mpr ⟨xs, inside⟩
    · exact Fin.forall_fin_succ.mpr ⟨unblocked.1, away⟩

/-- The finite cardinality in Theorem 4.4 forces every block to be finite,
even if its ground set is infinite. This does not require compatibility. -/
theorem finite_block_of_finite_tuples (hd : 0 < d) {S : Set V}
    (finite : (F.tupleSet S d).Finite) : S.Finite := by
  classical
  by_contra infinite
  let used := finite.toFinset.biUnion (fun w => univ.image w)
  obtain ⟨w, ⟨inside, good⟩, away⟩ := F.exists_good_away infinite used 0 F.zero_good d (by simp)
  have mem : w ∈ F.tupleSet S d := ⟨inside, by simpa using good⟩
  let i : Fin d := ⟨0, hd⟩
  exact away i (mem_biUnion.mpr ⟨w, finite.mem_toFinset.mpr mem, mem_image_of_mem w (mem_univ i)⟩)

open Cardinal in
/-- Proposition 4.3 for infinite blocks: after a good prefix, each positive
finite suffix length has exactly as many completions as the block has letters. -/
theorem mk_suffixSet_infinite {S : Set V} (infinite : S.Infinite) (A : Multiset V)
    (good : F.good A) (k : ℕ) (hk : A.card + (k + 1) ≤ d) :
    #(F.suffixSet S A (k + 1)) = #S := by
  classical
  let free := S \ (F.bad A : Set V)
  haveI : Infinite S := infinite.to_subtype
  haveI : Infinite free := (infinite.sdiff (F.bad A).finite_toSet).to_subtype
  have size : #S ≤ #free := by
    have le := le_mk_sdiff_add_mk S (F.bad A : Set V)
    change #S ≤ #free + #((F.bad A : Set V)) at le
    exact le.trans (add_eq_left (aleph0_le_mk free) (mk_le_aleph0.trans (aleph0_le_mk free))).le
  have extension (x : ↥free) : ∃ w ∈ F.suffixSet S A (k + 1), w 0 = x.val := by
    have ok : F.good (x.val ::ₘ A) := by
      by_contra bad
      exact x.property.2 ((F.mem_bad (by omega) good).2 bad)
    obtain ⟨w, ⟨inside, next⟩, _⟩ := F.exists_good_away infinite ∅ (x.val ::ₘ A) ok k
      (by rw [Multiset.card_cons]; omega)
    exact ⟨Fin.cons x.val w, ⟨Fin.forall_fin_succ.mpr ⟨x.property.1, inside⟩,
      by simpa [bag_cons, Multiset.add_cons, Multiset.cons_add] using next⟩, rfl⟩
  choose w mem first using extension
  refine le_antisymm ?_ (size.trans (mk_le_of_injective (f := fun x => (⟨w x, mem x⟩ :
    ↥(F.suffixSet S A (k + 1)))) ?_))
  · let liftWord (w : ↥(F.suffixSet S A (k + 1))) (i : Fin (k + 1)) : S :=
      ⟨w.val i, w.property.1 i⟩
    have inj : Function.Injective liftWord := by
      intro w u eq
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun eq i))
    refine (mk_le_of_injective inj).trans ?_
    simpa only [mk_arrow, lift_uzero, lift_mk_fin, power_natCast] using
      (power_nat_le (n := k + 1) (aleph0_le_mk S))
  · intro x y eq
    exact Subtype.ext ((first x).symm.trans ((congrArg (fun v => v.val 0) eq).trans (first y)))

open Cardinal in
theorem mk_suffixSet_zero (S : Set V) (A : Multiset V) (good : F.good A) :
    #(F.suffixSet S A 0) = 1 := by
  have eq : F.suffixSet S A 0 = Set.univ := by ext w; simp [suffixSet, good]
  rw [eq, mk_univ]
  simp

open Cardinal in
theorem mk_tupleSet_infinite {S : Set V} (infinite : S.Infinite) (hd : 0 < d) :
    #(F.tupleSet S d) = #S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simpa only [suffixSet, tupleSet, zero_add] using
    F.mk_suffixSet_infinite infinite 0 F.zero_good k (by simp)

/-- Exact domain of the shadow inequality for arbitrary subsets of an
arbitrary ambient set, whenever their family of good tuples is finite. -/
theorem theorem4_4_sets (hd : 0 < d) (B : Finset (Set V)) (U : Finset (Fin d → V))
    (family : ∀ w, w ∈ U ↔ ∃ S ∈ B, w ∈ F.tupleSet S d)
    (comp : ∀ S ∈ B, F.CompatibleSet S)
    (disj : (B : Set (Set V)).PairwiseDisjoint (fun S => F.tupleSet S d))
    {t : ℝ} (ht : (c (d - 1) : ℝ) ≤ t)
    (count : (U.card : ℝ) = ∏ i ∈ range d, (t - c i)) :
    (∏ i ∈ range (d - 1), (t - c i) ≤ ((U.image (initial (Nat.sub_le d 1))).card : ℝ)) ↔
      U.Nonempty ∨ ∏ i ∈ range (d - 1), (t - c i) = 0 := by
  classical
  have small (S : ↥B) : S.val.Finite :=
    F.finite_block_of_finite_tuples hd (U.finite_toSet.subset fun w hw =>
      (family w).2 ⟨S.val, S.property, hw⟩)
  let repr (S : ↥B) := (small S).toFinset
  have coe (S : ↥B) : (repr S : Set V) = S.val := (small S).coe_toFinset
  let blocks := B.attach.image repr
  have ct (S : ↥B) (w : Fin d → V) : w ∈ F.tuples (repr S) d ↔ w ∈ F.tupleSet S.val d := by
    rw [← coe S, F.tupleSet_coe]
    rfl
  have compatible : ∀ S ∈ blocks, F.Compatible S := by
    intro S hS
    obtain ⟨s, _, rfl⟩ := mem_image.mp hS
    rw [← F.compatibleSet_coe, coe]
    exact comp _ s.property
  have separate : (blocks : Set (Finset V)).PairwiseDisjoint (fun S => F.tuples S d) := by
    intro S hS T hT ne
    obtain ⟨s, _, rfl⟩ := mem_image.mp hS
    obtain ⟨r, _, rfl⟩ := mem_image.mp hT
    have neq : s.val ≠ r.val := fun e => ne (congrArg repr (Subtype.ext e))
    exact disjoint_left.mpr (fun {w} hw1 hw2 => Set.disjoint_left.mp
      (disj s.property r.property neq) ((ct s _).mp hw1) ((ct r _).mp hw2))
  have eq : F.family blocks = U := by
    ext w
    rw [family, Forbidding.family, mem_biUnion]
    constructor
    · rintro ⟨_, hs, hw⟩
      obtain ⟨s, _, rfl⟩ := mem_image.mp hs
      exact ⟨_, s.property, (ct s w).mp hw⟩
    · rintro ⟨S, hS, hw⟩
      let s : ↥B := ⟨S, hS⟩
      exact ⟨repr s, mem_image_of_mem repr (mem_attach _ s), (ct s w).mpr hw⟩
  simpa only [shadow, eq] using F.theorem4_4_domain blocks hd compatible separate ht (eq ▸ count)

end Forbidding

/-- Example 4.2: every subset is compatible with the distinct-entry system. -/
theorem Distinct.compatibleSet {V : Type*} [DecidableEq V] (d : ℕ) (S : Set V) :
    (Distinct.system V d).CompatibleSet S :=
  fun _ _ _ inside _ mem => inside _ (Multiset.mem_toFinset.mp mem)

/-- The assertion of Theorem 4.4 with its printed parameter range. -/
def PrintedTheorem4_4 : Prop :=
  ∀ {V : Type} [DecidableEq V] {d : ℕ} {c : ℕ → ℕ}
    (F : Forbidding V d c) (B : Finset (Set V)) (U : Finset (Fin d → V)), 0 < d →
    (∀ w, w ∈ U ↔ ∃ S ∈ B, w ∈ F.tupleSet S d) →
    (∀ S ∈ B, F.CompatibleSet S) →
    (B : Set (Set V)).PairwiseDisjoint (fun S => F.tupleSet S d) →
    ∀ t : ℝ, (c (d - 1) : ℝ) ≤ t →
    (U.card : ℝ) = ∏ i ∈ range d, (t - c i) →
    ∏ i ∈ range (d - 1), (t - c i) ≤ ((U.image (initial (Nat.sub_le d 1))).card : ℝ)

theorem not_printedTheorem4_4 : ¬ PrintedTheorem4_4 := by
  classical
  intro universal
  obtain ⟨_, _, ht, count, strict⟩ := theorem4_4_empty_boundary
  let F := Distinct.system (Fin 1) 2
  let A : Finset (Fin 1) := univ
  let B : Finset (Set (Fin 1)) := {↑A}
  have family (w) : w ∈ F.family {A} ↔ ∃ S ∈ B, w ∈ F.tupleSet S 2 := by
    simp [B, Forbidding.family]
  exact strict.not_ge (universal F B (F.family {A}) (by decide) family
    (fun s _ => Distinct.compatibleSet 2 s) (by simp [B]) 1 ht count)

end KKEntropy
