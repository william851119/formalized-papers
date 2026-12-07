import KInversions.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic

namespace KInversions

abbrev RankCode (n : ℕ) := (i : Fin n) → Fin (i.val+1)

/-- Algorithm B appends rank `r` and raises each previous value at least `r`. -/
def insertRank {n : ℕ} (p : Equiv.Perm (Fin n)) (r : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  finSuccEquivLast.trans (p.optionCongr.trans (finSuccEquiv' r).symm)

@[simp] theorem insertRank_last {n : ℕ} (p : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    insertRank p r (Fin.last n) = r := by simp [insertRank]

@[simp] theorem insertRank_old {n : ℕ} (p : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    insertRank p r i.castSucc = r.succAbove (p i) := by simp [insertRank]

private def removeAtLast {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Option (Fin n)) :=
  finSuccEquivLast.symm.trans (p.trans (finSuccEquiv' (p (Fin.last n))))

/-- Algorithm B* removes the last rank, lowering exactly the larger values. -/
def removeRank {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin n) :=
  (removeAtLast p).removeNone

theorem removeRank_spec {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    (p (Fin.last n)).succAbove (removeRank p i) = p i.castSucc := by
  let q := removeAtLast p
  have none : q none = none := by simp [q,removeAtLast]
  have some' : ∃ x, q (some i)=some x := by
    cases e : q (some i) with
    | some a => exact ⟨a,rfl⟩
    | none => exact False.elim (by simpa using q.injective (e.trans none.symm))
  have h := q.removeNone_some some'
  change some (removeRank p i) = finSuccEquiv' (p (Fin.last n)) (p (finSuccEquivLast.symm (some i))) at h
  rw [finSuccEquivLast_symm_some] at h
  exact (finSuccEquiv'_eq_some.mp h.symm).symm

@[simp] theorem remove_insertRank {n : ℕ} (p : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    removeRank (insertRank p r)=p := by
  apply Equiv.ext
  intro i
  apply Fin.succAbove_right_injective (p:=r)
  simpa using removeRank_spec (insertRank p r) i

@[simp] theorem insert_removeRank {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    insertRank (removeRank p) (p (Fin.last n)) = p := by
  apply Equiv.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simpa using removeRank_spec p j

def rankPerm : {n : ℕ} → RankCode n → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl _
  | n+1, b => insertRank (rankPerm (fun i : Fin n => b i.castSucc)) (b (Fin.last n))

def permutationRanks : {n : ℕ} → Equiv.Perm (Fin n) → RankCode n
  | 0, _ => fun i => i.elim0
  | n+1, p => Fin.lastCases (p (Fin.last n)) (fun i => permutationRanks (removeRank p) i)

theorem permutationRanks_rankPerm {n : ℕ} (b : RankCode n) : permutationRanks (rankPerm b)=b := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [rankPerm,permutationRanks]
    · simp only [rankPerm,permutationRanks,Fin.lastCases_castSucc, remove_insertRank]
      exact congrFun (ih (fun i => b i.castSucc)) j

theorem rankPerm_permutationRanks {n : ℕ} (p : Equiv.Perm (Fin n)) : rankPerm (permutationRanks p)=p := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [rankPerm,permutationRanks,Fin.lastCases_castSucc,Fin.lastCases_last]
    rw [ih,insert_removeRank]

def rankEquiv (n : ℕ) : RankCode n ≃ Equiv.Perm (Fin n) :=
  ⟨rankPerm,permutationRanks,permutationRanks_rankPerm,rankPerm_permutationRanks⟩

private theorem leftMin_old {n : ℕ} (p : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    LeftMin (insertRank p r) i.castSucc ↔ LeftMin p i := by
  constructor
  · intro h j ji
    have old := h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr ji)
    simpa only [insertRank_old,Fin.succAbove_lt_succAbove_iff] using old
  · intro h j
    refine Fin.lastCases ?_ (fun z => ?_) j
    · intro impossible
      exact False.elim (by have := i.castSucc_lt_last; omega)
    · intro zi
      simpa only [insertRank_old,Fin.succAbove_lt_succAbove_iff] using h z (Fin.castSucc_lt_castSucc_iff.mp zi)

private theorem leftMin_last {n : ℕ} (p : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    LeftMin (insertRank p r) (Fin.last n) ↔ r.val=0 := by
  constructor
  · intro h
    by_contra! nz
    have npos : 0<n := by have := r.isLt; omega
    let zero : Fin n := ⟨0,npos⟩
    let j := p.symm zero
    have lt := h j.castSucc j.castSucc_lt_last
    rw [insertRank_last,insertRank_old,Fin.lt_succAbove_iff_le_castSucc] at lt
    have : p j=zero := p.apply_symm_apply _
    rw [this] at lt
    exact nz (Nat.eq_zero_of_le_zero lt)
  · intro z j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · intro _
      rw [insertRank_last,insertRank_old,Fin.lt_succAbove_iff_le_castSucc]
      exact Fin.le_def.mpr (z ▸ Nat.zero_le _)

/-- The minimal rank marks exactly a new left-to-right minimum. -/
theorem rankPerm_leftMin {n : ℕ} (b : RankCode n) (i : Fin n) :
    LeftMin (rankPerm b) i ↔ (b i).val=0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact leftMin_last _ _
    · exact (leftMin_old _ _ _).trans (ih _ _)

/-- Bumping preserves old comparisons. At the new last position the comparison
is precisely the comparison of the last two input ranks. -/
theorem rankPerm_adjacent {n : ℕ} (b : RankCode n) (i j : Fin n) (adj : j.val=i.val+1) :
    rankPerm b i < rankPerm b j ↔ (b i).val < (b j).val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    let a (i : Fin n) := b i.castSucc
    have ine : i ≠ Fin.last n := by intro e; have := j.isLt; simp [e] at adj; omega
    let u := i.castPred ine
    have ei : u.castSucc=i := Fin.castSucc_castPred _ _
    rw [←ei] at adj ⊢
    revert adj
    refine Fin.lastCases ?_ (fun v => ?_) j
    · intro h
      change n = u.val+1 at h
      cases n with
      | zero => exact u.elim0
      | succ m =>
        have last : u=Fin.last m := Fin.ext (by simp; omega)
        rw [last]
        simp only [rankPerm,insertRank_last,insertRank_old,Fin.succAbove_lt_iff_castSucc_lt]
        rfl
    · intro h
      change (insertRank (rankPerm a) _ v.castSucc) > (insertRank (rankPerm a) _ u.castSucc) ↔ _
      simp only [insertRank_old,Fin.succAbove_lt_succAbove_iff]
      exact ih a u v h

end KInversions
