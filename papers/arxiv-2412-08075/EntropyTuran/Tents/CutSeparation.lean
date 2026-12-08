import EntropyTuran.Tents.CutForest
import EntropyTuran.Tents.PartitionWitness

namespace EntropyTuran.Tents
open CliquePowers Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {c N i : ℕ} {G : Finset (Finset V)}

def cutSet (C : Finset (Fin c)) (T : Finset (Fin N)) : Finset (CutVertex c N) := C.disjSum T

@[simp] theorem core_mem_cut (C : Finset (Fin c)) (T : Finset (Fin N)) (v : Fin c) :
    core v ∈ cutSet C T ↔ v ∈ C := inl_mem_disjSum

@[simp] theorem wing_mem_cut (C : Finset (Fin c)) (T : Finset (Fin N)) (m : Fin N) :
    wing m ∈ cutSet C T ↔ m ∈ T := inr_mem_disjSum

theorem cutSet_card (C : Finset (Fin c)) (T : Finset (Fin N)) :
    (cutSet C T).card = C.card + T.card := card_disjSum ..

theorem cut_subset {S T : Finset (CutVertex c N)}
    (left : ∀ v, core v ∈ S → core v ∈ T) (right : ∀m, wing m ∈ S → wing m ∈ T) : S ⊆ T := by
  intro x h
  cases x with
  | inl v => exact left v h
  | inr m => exact right (OrderDual.ofDual m) h

theorem cut_base_face (T : Finset (Fin N)) (first : ∃m∈T,m.val=0) (count : T.card=i+1) :
    (cutForest (c:=c) T first count).face (cutSet univ T) := by
  obtain ⟨m,hm,hz⟩ := first
  apply Or.inr
  refine ⟨wing m,cut_subset (fun v _ => core_in_wing _ _ _) (fun j hj => ?_)⟩
  apply (wing_in_wing T _ _).mpr
  by_cases eq : j=m
  · exact Or.inl eq
  · have ne : j.val ≠ m.val := fun e => eq (Fin.ext e)
    exact Or.inr ⟨(wing_mem_cut ..).mp hj,show m.val < j.val by omega⟩

private theorem cut_forbid_at (uni : Uniform G (c+i+1)) (free : TwoTentFree G (c+i+1))
    (T S : Finset (Fin N)) (t0 : ∃m∈T,m.val=0) (s0 : ∃m∈S,m.val=0)
    (tc : T.card = i+1) (sc : S.card = i+1) (m : Fin N) (mt : m ∉ T) (ms : m ∈ S)
    (old : ∀ j < m, j ∈ T ↔ j ∈ S) (z : CutVertex c N → V)
    (zt : PartialHom (cutForest T t0 tc).face G z) (zs : PartialHom (cutForest S s0 sc).face G z) : False := by
  let L := T.filter (m < ·)
  let R := T.filter (· < m)
  let A := cutSet (univ : Finset (Fin c)) L
  let B := cutSet (∅ : Finset (Fin c)) R
  let D := cutSet (univ : Finset (Fin c)) T
  have left_ne : L.Nonempty := by
    by_contra n
    have sub : T ⊆ S := by
      intro j hj
      have below : j < m := by
        rcases lt_trichotomy j m with h|h|h
        · exact h
        · exact (mt (h ▸ hj)).elim
        · exact (n ⟨j,mem_filter.mpr ⟨hj,h⟩⟩).elim
      exact (old j below).mp hj
    have eq := eq_of_subset_of_card_le sub (by omega)
    exact mt (eq.symm ▸ ms)
  have right_ne : R.Nonempty := by
    obtain ⟨j,hj,hz⟩ := t0
    have ne : m.val ≠ j.val := fun h => mt (Fin.ext h ▸ hj)
    exact ⟨j,mem_filter.mpr ⟨hj,show j.val < m.val by omega⟩⟩
  have split : A ∪ B = D := by
    apply Subset.antisymm
    · apply cut_subset (fun _ _ => (core_mem_cut ..).mpr (mem_univ _))
      intro j hj
      rcases mem_union.mp hj with h|h <;> exact (wing_mem_cut ..).mpr ((mem_filter.mp ((wing_mem_cut ..).mp h)).1)
    · apply cut_subset (fun j _ => mem_union_left _ ((core_mem_cut ..).mpr (mem_univ j)))
      intro j hj
      have h := (wing_mem_cut ..).mp hj
      rcases lt_trichotomy m j with lt|eq|lt
      · exact mem_union_left _ ((wing_mem_cut ..).mpr (mem_filter.mpr ⟨h,lt⟩))
      · exact (mt (eq.symm ▸ h)).elim
      · exact mem_union_right _ ((wing_mem_cut ..).mpr (mem_filter.mpr ⟨h,lt⟩))
  have sep : Disjoint A B := by
    apply disjoint_left.mpr
    rintro (a|b) ha hb
    · exact notMem_empty _ ((core_mem_cut ..).mp hb)
    · have lt := (mem_filter.mp ((wing_mem_cut ..).mp ha)).2
      exact lt.asymm ((mem_filter.mp ((wing_mem_cut ..).mp hb)).2)
  have leaf : insert (wing m) A ⊆ cutBag T (wing m) := by
    apply insert_subset ((wing_in_wing T _ _).mpr (Or.inl rfl))
    exact cut_subset (fun _ _ => core_in_wing ..) (fun j hj =>
      (wing_in_wing T j m).mpr (Or.inr (mem_filter.mp ((wing_mem_cut ..).mp hj))))
  have tip : insert (wing m) B ⊆ cutSet (univ : Finset (Fin c)) S := by
    apply insert_subset ((wing_mem_cut ..).mpr ms)
    apply cut_subset (fun j _ => (core_mem_cut ..).mpr (mem_univ j))
    intro j hj
    have jb := mem_filter.mp ((wing_mem_cut ..).mp hj)
    exact (wing_mem_cut ..).mpr ((old j jb.2).mp jb.1)
  obtain ⟨x,hx⟩ := left_ne
  obtain ⟨y,hy⟩ := right_ne
  apply no_partition free uni z D A B (wing m) (fun h => mt ((wing_mem_cut ..).mp h))
    (by simp [D,cutSet_card,tc,Nat.add_assoc]) split sep
    ⟨wing x,(wing_mem_cut ..).mpr hx⟩ ⟨wing y,(wing_mem_cut ..).mpr hy⟩
    (zt D (cut_base_face T t0 tc))
    (allowed_mono leaf (zt _ ((cutForest T t0 tc).bag_face (wing m))))
    (allowed_mono tip (zs _ (cut_base_face S s0 sc)))

/-- Distinct cutoff sequences have disjoint sets of homomorphisms into a
host avoiding the two-part tents (Lemma 7.4). -/
theorem cut_separation (uni : Uniform G (c+i+1)) (free : TwoTentFree G (c+i+1))
    (T S : Finset (Fin N)) (t0 : ∃m∈T,m.val=0) (s0 : ∃m∈S,m.val=0)
    (tc : T.card = i+1) (sc : S.card = i+1) (ne : T≠S) (z : CutVertex c N → V)
    (zt : PartialHom (cutForest T t0 tc).face G z) (zs : PartialHom (cutForest S s0 sc).face G z) : False := by
  let D := (T \ S) ∪ (S \ T)
  have dn : D.Nonempty := by
    by_contra! no
    apply ne
    ext j
    have absent : j ∉ D := by rw [no]; simp
    simp only [D,mem_union,mem_sdiff] at absent
    tauto
  let m := D.min' dn
  have old (j : Fin N) (lt : j < m) : j ∈ T ↔ j ∈ S := by
    have absent : j ∉ D := fun h => lt.not_ge (min'_le D j h)
    simp only [D,mem_union,mem_sdiff] at absent
    tauto
  rcases mem_union.mp (min'_mem D dn) with h|h
  · exact cut_forbid_at uni free S T s0 t0 sc tc m (mem_sdiff.mp h).2 (mem_sdiff.mp h).1
      (fun j h => (old j h).symm) z zs zt
  · exact cut_forbid_at uni free T S t0 s0 tc sc m (mem_sdiff.mp h).2 (mem_sdiff.mp h).1 old z zt zs

end
end EntropyTuran.Tents
