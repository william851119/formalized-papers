import EvenDegeneracy.Random.Transform

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

private theorem row_order (tier : J → ℕ) :
    ∃ e : Fin (Fintype.card J) ≃ J, ∀ i j, i<j → tier (e i)≤tier (e j) := by
  classical
  let leq : J → J → Bool := fun a b=>decide (tier a≤tier b)
  let xs := (univ : Finset J).toList.mergeSort leq
  have perm := List.mergeSort_perm (univ : Finset J).toList leq
  have len : xs.length=Fintype.card J := by simp [xs]
  have nd : xs.Nodup := perm.nodup_iff.mpr univ.nodup_toList
  have sur : Function.Surjective xs.get := by
    intro x; apply List.mem_iff_get.mp
    exact perm.mem_iff.mpr (by simp)
  let e := (finCongr len.symm).trans (Equiv.ofBijective xs.get ⟨List.nodup_iff_injective_get.mp nd,sur⟩)
  refine ⟨e,?_⟩
  have sorted := List.pairwise_mergeSort (le:=leq)
    (by simp [leq]; exact fun a b c=>le_trans)
    (by simp [leq]; exact fun a b=>le_total _ _) (univ : Finset J).toList
  intro i j h
  simpa [leq,e,xs] using List.pairwise_iff_getElem.mp sorted i.val j.val (by simpa [←len] using i.isLt)
    (by simpa [←len] using j.isLt) h

omit [Fintype I] in
private theorem layered_certs {r : ℕ} (η : ℝ) (A C : Fin r→Finset I)
    (inside : ∀j,C j⊆A j) (size : ∀j,η≤((C j).card:ℝ))
    (sep : ∀ i j,i<j → Disjoint (C i) (A j)) : Layered η A := by
  induction r with
  | zero => trivial
  | succ r ih =>
    refine ⟨(size 0).trans (Nat.cast_le.mpr (card_le_card ?_)),
      ih (fun j=>A j.succ) (fun j=>C j.succ) (fun j=>inside j.succ) (fun j=>size j.succ)
        (fun i j h=>sep _ _ (Fin.succ_lt_succ_iff.mpr h))⟩
    intro e he
    refine mem_sdiff.mpr ⟨inside 0 he,?_⟩
    rintro mem
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp mem
    exact disjoint_left.mp (sep 0 j.succ (Fin.succ_pos _)) he hj

/-- Subtract the next nested row at that center, leaving the last one unchanged. -/
def rowDifference (next : J→Option J) (A : J→Finset I) (j : J) :=
  match next j with
  | none => A j
  | some k => A j \ A k

private def subtractNext (next : J→Option J) : (J→Bit) →ₗ[Bit] (J→Bit) where
  toFun f j := match next j with | none=>f j | some k=>f j-f k
  map_add' f g := by funext j; cases h : next j <;> simp [Pi.add_apply,h]; abel
  map_smul' a f := by funext j; cases h : next j <;> simp [Pi.smul_apply,h,mul_sub]

omit [Fintype J] in
private theorem subtract_injective (next : J→Option J) (rank : J→ℕ)
    (down : ∀j k,next j=some k → rank k<rank j) : Function.Injective (subtractNext next) := by
  intro f g eq
  funext j
  induction h : rank j using Nat.strong_induction_on generalizing j with
  | h n ih =>
    have eqj := congrFun eq j
    change (match next j with | none=>f j | some k=>f j-f k)=
      (match next j with | none=>g j | some k=>g j-g k) at eqj
    cases hn : next j with
    | none => simpa [hn] using eqj
    | some k =>
      have eqk := ih (rank k) (h ▸ down j k hn) k rfl
      simpa [hn,eqk] using eqj

omit [Fintype I] in
/-- A finite collection of nested parity rows with certificates after taking consecutive
differences. The equivalence also gives their explicit enumeration for conditioning. -/
theorem transformed_of_differences (η : ℝ) (A C : J→Finset I) (next : J→Option J)
    (rank tier : J→ℕ) (down : ∀j k,next j=some k → rank k<rank j)
    (nested : ∀j k,next j=some k → A k⊆A j)
    (inside : ∀ j,C j⊆rowDifference next A j) (size : ∀j,η≤((C j).card:ℝ))
    (sep : ∀ i j,i≠j → tier i≤tier j → Disjoint (C i) (rowDifference next A j)) :
    ∃ e : Fin (Fintype.card J) ≃ J, Transformed η (fun i=>A (e i)) := by
  classical
  obtain ⟨e,mono⟩ := row_order tier
  let next' : Fin (Fintype.card J) → Option (Fin (Fintype.card J)) :=
    fun i=>(next (e i)).map e.symm
  have down' : ∀i k,next' i=some k → rank (e k)<rank (e i) := by
    intro i k h
    obtain ⟨z,he,hz⟩ := Option.map_eq_some_iff.mp h
    subst k; simpa using down _ _ he
  have inj := subtract_injective next' (rank ∘ e) down'
  let T := LinearEquiv.ofBijective (subtractNext next') ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨e,fun i=>rowDifference next A (e i),layered_certs η _
    (fun i=>C (e i)) (fun i=>inside _) (fun i=>size _) (fun i j hij=>
      sep _ _ (e.injective.ne (ne_of_lt hij)) (mono _ _ hij)),T.symm,?_⟩
  intro x
  apply T.injective
  rw [T.apply_symm_apply]
  funext i
  change (subtractNext next' (column (fun i=>A (e i)) x)) i = _
  cases h : next (e i) with
  | none => simp [subtractNext,next',column,rowDifference,h]
  | some k =>
    by_cases hk : x∈A k
    · simp [subtractNext,next',column,rowDifference,h,hk,nested _ _ h hk]
    · by_cases hi : x∈A (e i) <;> simp [subtractNext,next',column,rowDifference,h,hk,hi]

end
end EvenDegeneracy.UW
