import KInversions.StirlingInsert
import Mathlib.Data.List.Chain

namespace KInversions
open List

private theorem insert_left (L R : List ℕ) (g k n : ℕ) (bound : g≤L.length) :
    insertRun (L++R) g k n=insertRun L g k n++R := by
  simp [insertRun,take_append_of_le_length bound,drop_append_of_le_length bound,append_assoc]

private theorem insert_right (L R : List ℕ) (g k n : ℕ) (bound : L.length≤g) :
    insertRun (L++R) g k n=L++insertRun R (g-L.length) k n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le bound
  simp [insertRun,take_length_add_append,append_assoc]

theorem insert_old_record {n k} (σ : Stirling n k) (g : Fin (σ.word.length+1)) (b : Fin n) :
    WordRecord (stirInsert σ g).word b.val ↔ WordRecord σ.word b.val := by
  constructor
  · rintro ⟨L,R,eq,low⟩
    have filtered := congrArg (filter (fun x : ℕ => decide (x≠n))) eq
    rw [recover_stirInsert] at filtered
    refine ⟨_,_,by simpa [b.isLt.ne] using filtered,?_⟩
    intro x hx; exact low x (mem_of_mem_filter hx)
  · rintro ⟨L,R,eq,low⟩
    change WordRecord (insertRun σ.word g k n) _
    conv => lhs; arg 1; rw [eq]
    by_cases onLeft : g.val≤L.length
    · rw [insert_left _ _ _ _ _ onLeft]
      refine ⟨_,_,rfl,?_⟩
      intro x hx
      simp only [insertRun,mem_append,mem_replicate] at hx
      rcases hx with (h|⟨_,rfl⟩)|h
      · exact low _ (take_subset _ _ h)
      · exact b.isLt
      · exact low _ (drop_subset _ _ h)
    · have len : (L++[b.val]).length≤g.val := by simp; omega
      rw [show L++b.val::R=(L++[b.val])++R by simp,insert_right _ _ _ _ _ len]
      exact ⟨L,insertRun R (g.val-(L++[b.val]).length) k n,by simp,low⟩

private theorem record_head {w : List ℕ} {b x : ℕ} (rec : WordRecord w b)
    (head : w.head?=some x) : b≤x := by
  obtain ⟨L,R,rfl,low⟩ := rec
  cases L with
  | nil => simp at head; omega
  | cons a L =>
    have := low a (mem_cons_self ..)
    simp at head; omega

theorem insert_max_record {n k} (hk : 0<k) (σ : Stirling n k) (g : Fin (σ.word.length+1)) :
    WordRecord (stirInsert σ g).word n ↔ g.val=0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  constructor
  · intro rec
    by_contra nz
    have gl : g.val≤σ.word.length := by omega
    have len : (σ.word.take g.val).length=g.val := by simp [gl]
    cases h : σ.word.take g.val with
    | nil => simp [h] at len; omega
    | cons a L =>
      have mem : a∈σ.word.take g.val := by simp [h]
      have := σ.bounded _ (take_subset _ _ mem)
      have := record_head rec (x:=a) (by change (insertRun σ.word g (t+1) n).head?=_; simp [insertRun,h])
      omega
  · intro zero
    exact ⟨[],replicate t n++σ.word,by simp [stirInsert,insertRun,zero,replicate_succ],by simp⟩

private theorem plateau_outside {w L R : List ℕ} {k b a : ℕ} (count : w.count b=k)
    (lt : a<b) (eq : w=L++a::(replicate k b++R)) : b∉L ∧ b∉R := by
  rw [eq] at count
  simp [lt.ne] at count
  exact ⟨count_eq_zero.mp (by omega),count_eq_zero.mp (by omega)⟩

private theorem plateau_chain {w : List ℕ} {k b n : ℕ} (count : w.count b=k)
    (small : b<n) (plateau : WordPlateau k w b) : w.IsChain (fun x y => x=n → y≠b) := by
  obtain ⟨L,R,a,lt,eq⟩ := plateau
  obtain ⟨noL,noR⟩ := plateau_outside count lt eq
  let rel (x y : ℕ) := x=n → y≠b
  have of_no {l : List ℕ} (no : b∉l) : l.IsChain rel := by
    apply isChain_iff_getElem.mpr
    intro i hi _ eq
    exact no (eq ▸ getElem_mem (l:=l) (n:=i+1) hi)
  have of_small {l : List ℕ} (no : n∉l) : l.IsChain rel := by
    apply isChain_iff_getElem.mpr
    intro i hi eq
    exact False.elim (no (eq ▸ getElem_mem (l:=l) (n:=i) (by omega)))
  rw [eq,isChain_split]
  refine ⟨of_no (by simp [noL,Ne.symm lt.ne]),?_⟩
  change ((a::replicate k b)++R).IsChain rel
  apply (of_small (l:=a::replicate k b) (by simp [Ne.symm (lt.trans small).ne,Ne.symm small.ne])).append (of_no noR)
  intro x hx y hy _ eq
  exact noR (eq ▸ mem_of_head? hy)

theorem insert_old_plateau {n k} (hk : 0<k) (σ : Stirling n k)
    (g : Fin (σ.word.length+1)) (b : Fin n) :
    WordPlateau k (stirInsert σ g).word b.val ↔
      WordPlateau k σ.word b.val ∧ (σ.word.drop g.val).head?≠some b.val := by
  constructor
  · intro p
    constructor
    · obtain ⟨L,R,a,lt,eq⟩ := p
      have filtered := congrArg (filter (fun x : ℕ => decide (x≠n))) eq
      rw [recover_stirInsert] at filtered
      refine ⟨L.filter (fun x => decide (x≠n)),R.filter (fun x => decide (x≠n)),a,lt,?_⟩
      simpa [b.isLt.ne,(lt.trans b.isLt).ne,filter_replicate] using filtered
    · intro head
      obtain ⟨r,hr⟩ := head?_eq_some_iff.mp head
      have chain := plateau_chain ((stirInsert σ g).count b.castSucc) b.isLt p
      have eq : (stirInsert σ g).word=(σ.word.take g.val++replicate (k-1) n)++n::b.val::r := by
        change insertRun σ.word g k n=_
        have kt : k=(k-1)+1 := by omega
        have rep : replicate k n=replicate (k-1) n++[n] := by
          conv_lhs => rw [kt,replicate_add]
          simp
        simp [insertRun,rep,hr,append_assoc]
      exact isChain_iff_forall_rel_of_append_cons_cons.mp chain eq rfl rfl
  · rintro ⟨⟨L,R,a,lt,eq⟩,head⟩
    change WordPlateau k (insertRun σ.word g k n) _
    conv => arg 2; arg 1; rw [eq]
    by_cases before : g.val≤L.length
    · rw [insert_left _ _ _ _ _ before]
      exact ⟨_,_,_,lt,rfl⟩
    · let P := L++[a]
      have pre : P.length≤g.val := by simp [P]; omega
      have form : σ.word=P++(replicate k b.val++R) := by simpa [P] using eq
      have after : (P++replicate k b.val).length≤g.val := by
        by_contra bad
        have short : g.val-P.length<k := by simp at bad; omega
        have gap : g.val=P.length+(g.val-P.length) := by omega
        apply head
        conv => lhs; arg 1; arg 2; rw [form]
        rw [gap,drop_length_add_append,drop_append_of_le_length (by simp; omega),drop_replicate]
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show k-(g.val-P.length)≠0 by omega)
        simp [ht,replicate_succ]
      rw [show L++a::(replicate k b.val++R)=(P++replicate k b.val)++R by simp [P,append_assoc],
        insert_right _ _ _ _ _ after]
      exact ⟨L,insertRun R (g.val-(P++replicate k b.val).length) k n,a,lt,by simp [P,append_assoc]⟩

theorem insert_max_plateau {n k} (hk : 0<k) (σ : Stirling n k) (g : Fin (σ.word.length+1)) :
    WordPlateau k (stirInsert σ g).word n ↔ g.val≠0 := by
  constructor
  · rintro ⟨L,R,a,lt,eq⟩ zero
    obtain ⟨no,_⟩ := plateau_outside ((stirInsert σ g).count (Fin.last n)) lt eq
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have head := congrArg head? eq
    change (insertRun σ.word g (t+1) n).head?=_ at head
    cases L with
    | nil => simp [insertRun,zero,replicate_succ] at head; omega
    | cons a L => simp [insertRun,zero,replicate_succ] at head; exact no (by simp [head])
  · intro nz
    have gl : g.val≤σ.word.length := by omega
    have len : (σ.word.take g.val).length=g.val := by simp [gl]
    rcases eq_nil_or_concat' (σ.word.take g.val) with nil|⟨L,a,eq⟩
    · simp [nil] at len; omega
    · have mem : a∈σ.word.take g.val := by simp [eq]
      exact ⟨L,σ.word.drop g.val,a,σ.bounded _ (take_subset _ _ mem),by simp [stirInsert,insertRun,eq,append_assoc]⟩

end KInversions
