import KInversions.StirlingWord
import Mathlib.Data.List.TakeDrop

namespace KInversions
open List

/-- Insert the new maximum k times at a gap of the old word. -/
def insertRun (w : List ℕ) (g k n : ℕ) := w.take g ++ replicate k n ++ w.drop g

private theorem strip_before {x : ℕ} {xs P S : List ℕ} (no : x∉P) :
    (x::xs).Sublist (P++S) → (x::xs).Sublist S := by
  induction P with
  | nil => simp
  | cons a P ih =>
    intro h
    rcases sublist_cons_iff.mp h with rest|⟨l,eq,_⟩
    · exact ih (fun h => no (mem_cons_of_mem _ h)) rest
    · cases eq
      exact False.elim (no (mem_cons_self ..))

theorem insertRun_nested {w : List ℕ} {g k n : ℕ} (small : ∀ x∈w,x<n)
    (nested : ∀ a b : ℕ,a<b → ¬[b,a,b].Sublist w) :
    ∀ a b : ℕ,a<b → ¬[b,a,b].Sublist (insertRun w g k n) := by
  let L := w.take g
  let R := w.drop g
  have split : L++R=w := take_append_drop ..
  have lowL {x} (h : x∈L) := small x (split ▸ mem_append_left R h)
  have lowR {x} (h : x∈R) := small x (split ▸ mem_append_right L h)
  have noL : n∉L := fun h => (Nat.lt_irrefl n) (lowL h)
  have noR : n∉R := fun h => (Nat.lt_irrefl n) (lowR h)
  intro a b ab bad
  change [b,a,b].Sublist (L++replicate k n++R) at bad
  by_cases eq : b=n
  · subst b
    rw [append_assoc] at bad
    have h := (strip_before noL bad).reverse
    simp only [reverse_append,reverse_replicate,reverse_cons,reverse_nil,nil_append,
      cons_append] at h
    have no : n∉R.reverse := by simpa using noR
    have inside := strip_before no h
    have contains := inside.subset (by simp : a∈[n,a,n])
    exact (Nat.ne_of_lt ab) (eq_of_mem_replicate contains)
  · have an : a≠n := by
      intro an
      have bm := bad.subset (by simp : b∈[b,a,b])
      simp only [mem_append,mem_replicate] at bm
      rcases bm with (inL|⟨_,same⟩)|inR
      · exact (by have := lowL inL; omega)
      · exact eq same
      · exact (by have := lowR inR; omega)
    have keep (xs : List ℕ) (no : n∉xs) : xs.filter (fun x => decide (x≠n))=xs := by
      apply filter_eq_self.mpr
      intro x hx; simp only [decide_eq_true_eq]; exact fun e => no (e ▸ hx)
    have filtered := bad.filter (p:=fun x => decide (x≠n))
    simp only [filter_append,keep L noL,keep R noR,filter_replicate] at filtered
    apply nested a b ab
    simpa [eq,an,split] using filtered

def stirInsert {n k : ℕ} (σ : Stirling n k) (g : Fin (σ.word.length+1)) : Stirling (n+1) k where
  word := insertRun σ.word g k n
  bounded := by
    intro x hx
    simp only [insertRun,mem_append,mem_replicate] at hx
    rcases hx with (hl|⟨_,rfl⟩)|hr
    · exact (σ.bounded x (List.take_subset _ _ hl)).trans (Nat.lt_succ_self _)
    · omega
    · exact (σ.bounded x (List.drop_subset _ _ hr)).trans (Nat.lt_succ_self _)
  count := by
    intro i
    have count := congrArg (List.count i.val) (take_append_drop g.val σ.word)
    simp only [count_append] at count
    by_cases eq : i.val=n
    · have no : n∉σ.word := fun hx => (Nat.lt_irrefl _) (σ.bounded n hx)
      simp [insertRun,eq,List.count_eq_zero.mpr no] at count ⊢
      omega
    · have hi : i.val<n := by omega
      have h := σ.count ⟨i.val,hi⟩
      simpa [insertRun,count_replicate,eq,Ne.symm eq,count] using h
  nested := insertRun_nested σ.bounded σ.nested

private theorem after_first {n : ℕ} (w : List ℕ) (bound : ∀ x∈w,x≤n)
    (avoid : ∀ a<n,¬[a,n].Sublist w) :
    ∃ R : List ℕ,w=replicate (w.count n) n++R ∧ n∉R := by
  induction w with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a w ih =>
    by_cases eq : a=n
    · subst a
      obtain ⟨R,split,no⟩ := ih (fun x hx => bound x (mem_cons_of_mem _ hx))
        (fun a lt bad => avoid a lt (bad.cons _))
      exact ⟨R,by simpa [count_cons,replicate_succ] using congrArg (n::·) split,no⟩
    · have small := lt_of_le_of_ne (bound _ (mem_cons_self ..)) eq
      have no : n∉w := fun h => avoid a small ((singleton_sublist.mpr h).cons_cons a)
      exact ⟨a::w,by simp [eq,count_eq_zero.mpr no],by simp [Ne.symm eq,no]⟩

private theorem max_split {n : ℕ} (w : List ℕ) (bound : ∀ x∈w,x≤n)
    (avoid : ∀ a<n,¬[n,a,n].Sublist w) :
    ∃ L R : List ℕ,w=L++replicate (w.count n) n++R ∧ n∉L ∧ n∉R := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a w ih =>
    have bound' (x) (hx : x∈w) := bound x (mem_cons_of_mem a hx)
    by_cases eq : a=n
    · subst a
      obtain ⟨R,split,no⟩ := after_first w bound' (fun a lt bad => avoid a lt (bad.cons_cons _))
      exact ⟨[],R,by simpa [count_cons,replicate_succ] using congrArg (n::·) split,by simp,no⟩
    · obtain ⟨L,R,split,noL,noR⟩ := ih bound' (fun a lt bad => avoid a lt (bad.cons _))
      exact ⟨a::L,R,by simpa [count_cons,eq] using congrArg (a::·) split,by simp [Ne.symm eq,noL],noR⟩

theorem recover_stirInsert {n k : ℕ} (σ : Stirling n k) (g : Fin (σ.word.length+1)) :
    (stirInsert σ g).word.filter (fun x => decide (x≠n))=σ.word := by
  let L := σ.word.take g.val
  let R := σ.word.drop g.val
  have keep (xs : List ℕ) (sub : xs⊆σ.word) : xs.filter (fun x => decide (x≠n))=xs := by
    apply filter_eq_self.mpr
    intro x hx; simpa using (σ.bounded x (sub hx)).ne
  change (L++replicate k n++R).filter _=_
  simp only [filter_append,keep L (take_subset ..),keep R (drop_subset ..),filter_replicate]
  simp [L,R]

theorem position_stirInsert {n k : ℕ} (hk : 0<k) (σ : Stirling n k) (g : Fin (σ.word.length+1)) :
    (stirInsert σ g).word.idxOf n=g.val := by
  let L := σ.word.take g.val
  let R := σ.word.drop g.val
  have no : n∉L := fun h => (Nat.lt_irrefl _) (σ.bounded _ (take_subset _ _ h))
  have gl : g.val≤σ.word.length := by omega
  change (L++replicate k n++R).idxOf n=g.val
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [append_assoc,idxOf_append,if_neg no]
  simp [replicate_succ,L,gl]

theorem insert_surj {n k : ℕ} (w : Stirling (n+1) k) :
    ∃ (σ : Stirling n k) (g : Fin (σ.word.length+1)),stirInsert σ g=w := by
  obtain ⟨L,R,eq,noL,noR⟩ := max_split w.word (fun x hx => Nat.le_of_lt_succ (w.bounded x hx))
    (fun a ha => w.nested a n ha)
  have cnt : w.word.count n=k := w.count (Fin.last n)
  rw [cnt] at eq
  have sub : (L++R).Sublist w.word := by
    rw [eq]; exact (sublist_append_left L (replicate k n)).append_right R
  have no : n∉L++R := by simp [noL,noR]
  let σ : Stirling n k := {
    word := L++R
    bounded := fun x hx => lt_of_le_of_ne (Nat.le_of_lt_succ (w.bounded x (sub.subset hx)))
      (fun e => no (e ▸ hx))
    count := by
      intro i; have h := w.count i.castSucc
      rw [eq] at h
      simpa [count_replicate,i.isLt.ne,Ne.symm i.isLt.ne] using h
    nested := fun a b ab bad => w.nested a b ab (bad.trans sub) }
  let g : Fin (σ.word.length+1) := ⟨L.length,by dsimp [σ]; simp; omega⟩
  refine ⟨σ,g,Stirling.ext ?_⟩
  change (L++R).take L.length ++ replicate k n ++ (L++R).drop L.length=w.word
  simpa using eq.symm

/-- Removing the unique run of maximal letters and retaining its gap
is the first step in the recursive bijection of Lemma 12. -/
noncomputable def stirGapGrowth (n k : ℕ) (hk : 0<k) :
    Stirling (n+1) k ≃ Σ σ : Stirling n k, Fin (σ.word.length+1) :=
  (Equiv.ofBijective (fun z : Σ σ : Stirling n k, Fin (σ.word.length+1) => stirInsert z.1 z.2) (by
    constructor
    · rintro ⟨σ,g⟩ ⟨τ,h⟩ same
      have word := congrArg Stirling.word same
      have old := congrArg (List.filter (fun x : ℕ => decide (x≠n))) word
      rw [recover_stirInsert,recover_stirInsert] at old
      have equal : σ=τ := Stirling.ext old
      subst τ
      have gap := congrArg (List.idxOf n) word
      rw [position_stirInsert hk,position_stirInsert hk] at gap
      exact congrArg (Sigma.mk σ) (Fin.ext gap)
    · intro w
      obtain ⟨σ,g,h⟩ := insert_surj w
      exact ⟨⟨σ,g⟩,h⟩)).symm

@[simp] theorem stirGapGrowth_back (n k : ℕ) (hk : 0<k) (σ : Stirling n k)
    (g : Fin (σ.word.length+1)) : (stirGapGrowth n k hk).symm ⟨σ,g⟩=stirInsert σ g := rfl

end KInversions
