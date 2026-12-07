import KInversions.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin

namespace KInversions
open Finset
variable {n : ℕ}

/-- Each left-minimum block is labelled by the smallest permutation value seen
so far. The label is its first value. -/
def priorValues (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) := (Iic i).image π

def blockHead (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  (priorValues π i).min' ⟨π i,mem_image.mpr ⟨i,mem_Iic.mpr le_rfl,rfl⟩⟩

theorem blockHead_le {π : Equiv.Perm (Fin n)} {j i : Fin n} (hj : j≤i) :
    blockHead π i ≤ π j := min'_le _ _ (mem_image.mpr ⟨j,mem_Iic.mpr hj,rfl⟩)

theorem blockHead_attained (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ j≤i,π j=blockHead π i := by
  have mem : blockHead π i∈priorValues π i := min'_mem _ _
  obtain ⟨j,hj,eq⟩ := mem_image.mp mem
  exact ⟨j,mem_Iic.mp hj,eq⟩

theorem blockHead_antitone (π : Equiv.Perm (Fin n)) : Antitone (blockHead π) := by
  intro i j ij
  obtain ⟨k,hk,eq⟩ := blockHead_attained π i
  exact (blockHead_le (hk.trans ij)).trans_eq eq

theorem leftMin_iff_head {π : Equiv.Perm (Fin n)} {i : Fin n} : LeftMin π i ↔ π i=blockHead π i := by
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := blockHead_attained π i
    rcases hj.eq_or_lt with rfl|lt
    · exact eq
    · have := (h j lt).trans_le (eq.trans_le (blockHead_le (π:=π) (i:=i) le_rfl))
      exact (lt_irrefl _ this).elim
  · intro eq j lt
    refine lt_of_le_of_ne (eq.trans_le (blockHead_le lt.le)) ?_
    exact π.injective.ne lt.ne'

/-- The block label as a function of permutation values. It stays unchanged
under any reordering within the blocks that fixes each first value. -/
def headOfValue (π : Equiv.Perm (Fin n)) (x : Fin n) : Fin n := blockHead π (π.symm x)

@[simp] theorem headOfValue_apply (π : Equiv.Perm (Fin n)) (i : Fin n) :
    headOfValue π (π i)=blockHead π i := by simp [headOfValue]

theorem headOfValue_le (π : Equiv.Perm (Fin n)) (x : Fin n) : headOfValue π x≤x :=
  (blockHead_le (π:=π) (i:=π.symm x) le_rfl).trans_eq (π.apply_symm_apply _)

theorem blockHead_is_head (π : Equiv.Perm (Fin n)) (i : Fin n) :
    headOfValue π (blockHead π i)=blockHead π i := by
  obtain ⟨j,hj,eq⟩ := blockHead_attained π i
  rw [←eq,headOfValue_apply]
  exact le_antisymm (blockHead_le le_rfl) (eq.le.trans (blockHead_antitone π hj))

theorem blockHead_color {k : ℕ} (B : BlockPerm n k) (i : Fin n) :
    (B.color (blockHead B.perm i)).val=0 := by
  let x := blockHead B.perm i
  have h : LeftMin B.perm (B.perm.symm x) :=
    leftMin_iff_head.mpr ((B.perm.apply_symm_apply x).trans (blockHead_is_head _ _).symm)
  simpa using B.color_min (B.perm.symm x) h

/-- Moving to the next block at adjacent positions makes the second position
a strict new minimum. -/
theorem adjacent_change {π : Equiv.Perm (Fin n)} {i j : Fin n} (adj : j.val=i.val+1)
    (diff : blockHead π i≠blockHead π j) : LeftMin π j ∧ π j<π i := by
  have lt : i<j := by change i.val<j.val; omega
  have strict := lt_of_le_of_ne (blockHead_antitone π lt.le) diff.symm
  obtain ⟨x,xj,eq⟩ := blockHead_attained π j
  have ex : x=j := by
    by_contra ne
    have xi : x≤i := by have := Fin.lt_def.mp (lt_of_le_of_ne xj ne); change x.val≤i.val; omega
    exact (not_lt_of_ge (blockHead_le xi)) (eq.trans_lt strict)
  subst x
  exact ⟨leftMin_iff_head.mpr eq,eq.trans_lt (strict.trans_le (blockHead_le le_rfl))⟩

/-- A permutation of the values preserving these blocks and fixing their first
values leaves every prefix minimum unchanged. -/
theorem blockHead_relabel (π e : Equiv.Perm (Fin n))
    (fiber : ∀ x, headOfValue π (e x)=headOfValue π x)
    (first : ∀ i, e (blockHead π i)=blockHead π i) (i : Fin n) :
    blockHead (π.trans e) i=blockHead π i := by
  obtain ⟨j,ji,eq⟩ := blockHead_attained π i
  have up := blockHead_le (π:=π.trans e) ji
  change blockHead (π.trans e) i ≤ e (π j) at up
  rw [eq,first] at up
  apply le_antisymm up
  obtain ⟨u,ui,h⟩ := blockHead_attained (π.trans e) i
  change e (π u)=_ at h
  calc _ ≤ blockHead π u := blockHead_antitone π ui
       _ = headOfValue π (e (π u)) := by rw [fiber,headOfValue_apply]
       _ ≤ e (π u) := headOfValue_le _ _
       _ = _ := h

theorem headOfValue_relabel (π e : Equiv.Perm (Fin n))
    (fiber : ∀ x, headOfValue π (e x)=headOfValue π x)
    (first : ∀ i,e (blockHead π i)=blockHead π i) :
    headOfValue (π.trans e)=headOfValue π := by
  funext x
  obtain ⟨i,rfl⟩ := (π.trans e).surjective x
  rw [headOfValue_apply,blockHead_relabel π e fiber first]
  change _ = headOfValue π (e (π i))
  rw [fiber,headOfValue_apply]

theorem leftMin_relabel (π e : Equiv.Perm (Fin n))
    (fiber : ∀ x, headOfValue π (e x)=headOfValue π x)
    (first : ∀ i,e (blockHead π i)=blockHead π i) (i : Fin n) :
    LeftMin (π.trans e) i ↔ LeftMin π i := by
  rw [leftMin_iff_head,leftMin_iff_head,blockHead_relabel π e fiber first]
  change e (π i)=blockHead π i ↔ _
  rw [←first i,e.injective.eq_iff]
  simp [first]

end KInversions
