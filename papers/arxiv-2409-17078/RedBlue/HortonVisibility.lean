import RedBlue.HortonGeometry

namespace RedBlue.HortonUpper
open ConvexHoles Finset
open scoped Classical
noncomputable section

def halfSize (n : ℕ) (odd : Bool) : ℕ := if odd then n/2 else (n+1)/2

def slot (n : ℕ) (odd : Bool) (i : Fin (halfSize n odd)) : Fin n :=
  ⟨2*i.val + (if odd then 1 else 0),by
    have h := i.isLt
    cases odd <;> simp only [halfSize,Bool.false_eq_true,ite_false,ite_true] at * <;> omega⟩

theorem slot_mono (n : ℕ) (b : Bool) : StrictMono (slot n b) := by
  intro i j h
  change i.val<j.val at h
  change 2*i.val+_ < 2*j.val+_
  omega

private theorem offset_mem {n : ℕ} (odd : Bool) (i : Fin n) :
    (∃ k,slot n odd k=i) ↔ i.val%2=(if odd then 1 else 0) := by
  constructor
  · rintro ⟨k,rfl⟩
    cases odd <;> simp [slot]
  · intro h
    have bound := i.isLt
    refine ⟨⟨i.val/2,?_⟩,?_⟩
    · cases odd <;> simp [halfSize] at * <;> omega
    · apply Fin.ext
      change 2*(i.val/2)+(if odd then 1 else 0)=i.val
      cases odd <;> simp only [Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;> omega

theorem slot_cases {n : ℕ} (b : Bool) (i : Fin n) :
    (∃ k,slot n b k=i) ∨ ∃ k,slot n (!b) k=i := by
  simp only [offset_mem]
  cases b <;> simp <;> omega

private theorem middle_slot {n : ℕ} (b : Bool) (i j : Fin n)
    (gap : i.val+1<j.val)
    (mixed : ¬((∃ k,slot n b k=i) ∧ (∃ k,slot n b k=j))) :
    ∃ l, i < slot n b l ∧ slot n b l < j := by
  simp only [offset_mem] at mixed
  let u : Fin n := ⟨i.val+1,by have := j.isLt; omega⟩
  by_cases hu : u.val%2=(if b then 1 else 0)
  · obtain ⟨l,el⟩ := (offset_mem b u).mpr hu
    exact ⟨l,el ▸ (show i<u from Nat.lt_succ_self _),el ▸ gap⟩
  · have enough : i.val+2<j.val := by
      dsimp [u] at hu
      cases b <;> simp at * <;> omega
    let v : Fin n := ⟨i.val+2,by have := j.isLt; omega⟩
    have hv : v.val%2=(if b then 1 else 0) := by
      dsimp [u] at hu
      dsimp [v]
      cases b <;> simp at * <;> omega
    obtain ⟨l,el⟩ := (offset_mem b v).mpr hv
    exact ⟨l,el ▸ (show i<v from by change i.val < i.val+2; omega),el ▸ enough⟩

/-- A pair visible from the side s has no point strictly on that side
between its endpoints in x-order. -/
def visible {n : ℕ} (s : ℝ) (H : Fin n → Point) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1<p.2 ∧ ∀ k, p.1<k → k<p.2 →
    s*planarOrientation (H p.1) (H p.2) (H k) ≤ 0

@[simp] theorem mem_visible {n : ℕ} {s : ℝ} {H : Fin n → Point} {i j : Fin n} :
    (i,j) ∈ visible s H ↔ i<j ∧ ∀ k, i<k → k<j → s*planarOrientation (H i) (H j) (H k) ≤ 0 := by
  simp [visible]

private def adjacent (n : ℕ) := univ.filter fun p : Fin n × Fin n => p.2.val=p.1.val+1

private theorem adjacent_bound (n : ℕ) : (adjacent n).card ≤ n-1 := by
  have le : (adjacent n).card ≤ (range (n-1)).card := by
    apply card_le_card_of_injOn (fun p : Fin n × Fin n => p.1.val)
    · intro p hp
      have h := (mem_filter.mp hp).2
      apply mem_range.mpr
      change p.1.val<n-1
      have := p.2.isLt
      omega
    · intro p hp q hq eq
      have h := (mem_filter.mp hp).2
      have h' := (mem_filter.mp hq).2
      change p.1.val=q.1.val at eq
      exact Prod.ext (Fin.ext eq) (Fin.ext (by omega))
  simpa using le

/-- From a chosen side, X is the inward child and Y is the outward child. -/
def facing {m n : ℕ} (s : ℝ) (X : Fin m → Point) (Y : Fin n → Point) : Prop :=
  (∀ i j, i<j → ∀ k, 0<s*planarOrientation (X i) (X j) (Y k)) ∧
  (∀ i j, i<j → ∀ k, s*planarOrientation (Y i) (Y j) (X k)<0)

private theorem split_visible {n : ℕ} (H : Fin n → Point) (s : ℝ) (out : Bool)
    (faces : facing s (H ∘ slot n (!out)) (H ∘ slot n out)) :
    (visible s H).card ≤ n-1 + (visible s (H ∘ slot n out)).card := by
  let f := slot n out
  let idp (p : Fin (halfSize n out) × Fin (halfSize n out)) := (f p.1,f p.2)
  let V := visible s (H ∘ f)
  have incl : visible s H ⊆ adjacent n ∪ V.image idp := by
    rintro ⟨i,j⟩ h
    obtain ⟨ij,v⟩ := mem_visible.mp h
    by_cases both : (∃ k,slot n out k=i) ∧ ∃ k,slot n out k=j
    · obtain ⟨⟨a,rfl⟩,b,rfl⟩ := both
      apply mem_union_right _ (mem_image.mpr ⟨(a,b),mem_visible.mpr ⟨(slot_mono n out).lt_iff_lt.mp ij,?_⟩,rfl⟩)
      intro k ak kb
      exact v _ (slot_mono n out ak) (slot_mono n out kb)
    · apply mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      change j.val=i.val+1
      by_contra wrong
      have gap : i.val+1<j.val := by change i.val<j.val at ij; omega
      obtain ⟨k,ik,kj⟩ := middle_slot out i j gap both
      have bad := v _ ik kj
      rcases slot_cases out i with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
        rcases slot_cases out j with ⟨b,rfl⟩|⟨b,rfl⟩
      · exact both ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      · have h := faces.2 a k ((slot_mono n out).lt_iff_lt.mp ik) b
        dsimp only [Function.comp_apply] at h
        rw [orientation_swap,mul_neg] at bad
        linarith
      · have h := faces.2 k b ((slot_mono n out).lt_iff_lt.mp kj) a
        dsimp only [Function.comp_apply] at h
        rw [orientation_swap,orientation_cyclic,mul_neg] at bad
        linarith
      · exact bad.not_gt (faces.1 a b ((slot_mono n (!out)).lt_iff_lt.mp ij) k)
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add (adjacent_bound n) card_image_le))

private theorem facing_choice {n : ℕ} (H : Fin n → Point) (s : ℝ) (ne : s ≠ 0)
    (sep : DeepBelow (H ∘ evenPosition) (H ∘ oddPosition) ∨
      DeepBelow (H ∘ oddPosition) (H ∘ evenPosition)) :
    ∃ out : Bool, facing s (H ∘ slot n (!out)) (H ∘ slot n out) := by
  rcases lt_or_gt_of_ne ne with neg|pos
  · rcases sep with normal|reverse
    · exact ⟨false,fun i j h k => mul_pos_of_neg_of_neg neg (normal.2 i j h k),
        fun i j h k => mul_neg_of_neg_of_pos neg (normal.1 i j h k)⟩
    · exact ⟨true,fun i j h k => mul_pos_of_neg_of_neg neg (reverse.2 i j h k),
        fun i j h k => mul_neg_of_neg_of_pos neg (reverse.1 i j h k)⟩
  · rcases sep with normal|reverse
    · exact ⟨true,fun i j h k => mul_pos pos (normal.1 i j h k),
        fun i j h k => mul_neg_of_pos_of_neg pos (normal.2 i j h k)⟩
    · exact ⟨false,fun i j h k => mul_pos pos (reverse.1 i j h k),
        fun i j h k => mul_neg_of_pos_of_neg pos (reverse.2 i j h k)⟩

theorem visible_bound {n : ℕ} {H : Fin n → Point} (horton : PlanarHorton H) (s : ℝ) (ne : s ≠ 0) :
    (visible s H).card ≤ 2*n := by
  induction horton with
  | @small n H small ord =>
    have cap : (visible s H).card ≤ n*n := by
      simpa using (card_le_univ (visible s H))
    exact cap.trans (Nat.mul_le_mul_right n small)
  | @split n H size ord ev od sep ihE ihO =>
    obtain ⟨out,faces⟩ := facing_choice H s ne sep
    have next := split_visible H s out faces
    have ih : (visible s (H ∘ slot n out)).card ≤ 2*halfSize n out := by
      cases out
      · exact ihE
      · exact ihO
    exact next.trans ((Nat.add_le_add_left ih _).trans (by cases out <;> simp [halfSize] <;> omega))

end
end RedBlue.HortonUpper
