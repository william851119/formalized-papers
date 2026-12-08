import EvenDegeneracy.NextGeometry

namespace EvenDegeneracy.UW.Prefix
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

private theorem old_iff {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] (f : K ↪ J)
    (x y : J → Bit) : inside (oldRows f) x=inside (oldRows f) y ↔
      ∀ j, (∀ k, f k≠j) → x j=y j := by
  constructor
  · intro h j off
    exact congrFun h ⟨j,by simp [oldRows,off]⟩
  · intro h
    funext j
    apply h
    rintro k eq
    exact (mem_sdiff.mp j.property).2 (mem_map.mpr ⟨k,mem_univ _,eq⟩)

/-- Dropping the prospective visit leaves exactly the rows observed at the
successful prefix, including the pivot parity when it is included in P. -/
theorem old_visit_iff (A P : Finset V) (x y : Pair V → Bit) :
    inside (oldRows (F.visitRows P)) (rowBits (F.fullRows true A P) x)=
    inside (oldRows (F.visitRows P)) (rowBits (F.fullRows true A P) y) ↔
    rowBits (F.fullRows false A P) x=rowBits (F.fullRows false A P) y := by
  rw [old_iff,funext_iff]
  constructor
  · intro h i
    rcases i with _ | (u|k)
    · exact h none (fun _ => by simp [visitRows])
    · exact h (some (.inl u)) (fun w eq => nomatch (Option.some.inj eq : Sum.inr (F.visitKey w)=Sum.inl u))
    · have b : k.val.1.val<F.order.length := by simpa only [Bool.toNat_false,Nat.add_zero] using k.val.1.isLt
      let k' : (F.grid true).Key := ⟨(⟨k.val.1.val,by simp [b.le]⟩,k.val.2),k.property⟩
      apply h (some (.inr k'))
      intro w eq
      have same := congrArg (fun t : (F.grid true).Key => t.val.1.val) (Sum.inr.inj (Option.some.inj eq))
      change F.order.length=k.val.1.val at same
      exact (ne_of_lt b) same.symm
  · intro h i off
    rcases i with _ | (u|k)
    · exact h none
    · exact h (some (.inl u))
    · by_cases earlier : k.val.1.val<F.order.length
      · let k' : (F.grid false).Key := ⟨(⟨k.val.1.val,by simpa⟩,k.val.2),k.property⟩
        exact h (some (.inr k'))
      · have bound := k.val.1.isLt
        have last : k.val.1.val=F.order.length := by simp at bound; omega
        have cand := (F.candidate_index true k.val.1 k.val.2).mpr k.property
        rw [last] at cand
        let w : F.current := ⟨k.val.2,cand⟩
        apply False.elim (off w ?_)
        change some (Sum.inr (F.visitKey w))=some (Sum.inr k)
        congr 2
        apply Subtype.ext
        exact Prod.ext (Fin.ext last.symm) rfl

/-- The principal row for a fresh U-vertex is the only extra row in the
one-bit query. The remaining rows agree precisely on the prefix's index set. -/
theorem old_pivot_iff (A P : Finset V) (u : V) (new : u∉P) (x y : Pair V → Bit) :
    let j : (F.grid false).Index (insert u P) := some (.inl ⟨u,mem_insert_self ..⟩)
    let bits := F.fullRows false A (insert u P)
    (∀ i, i≠j → rowBits bits x i=rowBits bits y i) ↔
      rowBits (F.fullRows false A P) x=rowBits (F.fullRows false A P) y := by
  dsimp only
  rw [funext_iff]
  constructor
  · intro h i
    rcases i with _ | (v|k)
    · exact h none (by simp)
    · let v' : ↥(insert u P) := ⟨v.val,mem_insert_of_mem v.property⟩
      apply h (some (.inl v'))
      intro eq
      have same : v.val=u := congrArg Subtype.val (Sum.inl.inj (Option.some.inj eq))
      exact new (same ▸ v.property)
    · exact h (some (.inr k)) (by simp)
  · intro h i off
    rcases i with _ | (v|k)
    · exact h none
    · have ne : v.val≠u := fun eq => off (congrArg (fun a => some (Sum.inl a)) (Subtype.ext eq))
      exact h (some (.inl ⟨v.val,(mem_insert.mp v.property).resolve_left ne⟩))
    · exact h (some (.inr k))

end
end EvenDegeneracy.UW.Prefix
