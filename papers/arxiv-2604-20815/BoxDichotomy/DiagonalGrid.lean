import BoxDichotomy.Canonical
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace BoxDichotomy.Diagonal
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] {n : I→ℕ}

abbrev Grid (n : I→ℕ) := ∀ i,Fin (n i)
def level (w : Grid n) := univ.inf' univ_nonempty (fun i=>(w i).val)
theorem level_le (w : Grid n) (i : I) : level w ≤ w i := inf'_le _ (mem_univ i)

abbrev Boundary (n : I→ℕ) := {b : Grid n // ∃i,(b i).val=0}
def base (w : Grid n) : Boundary n :=
  ⟨fun i=>⟨(w i).val-level w,lt_of_le_of_lt (Nat.sub_le ..) (w i).isLt⟩,by
    obtain ⟨j,_,eq⟩ := exists_mem_eq_inf' univ_nonempty (fun i=>(w i).val)
    exact ⟨j,by change (w j).val-level w=0; exact Nat.sub_eq_zero_of_le eq.ge⟩⟩

abbrev Slice (b : Boundary n) := {w : Grid n // base w=b}

theorem slice_coord (b : Boundary n) (w : Slice b) (i : I) :
    ((b.val i).val+level w.val)=(w.val i).val := by
  obtain ⟨v,rfl⟩ := w
  exact Nat.sub_add_cancel (level_le v i)

theorem slice_coord_mono {b : Boundary n} {v w : Slice b} (h : level v.val≤level w.val) (i : I) :
    v.val i ≤ w.val i := by
  rw [Fin.le_iff_val_le_val,←slice_coord b v i,←slice_coord b w i]
  omega

theorem slice_inj {b : Boundary n} (i : I) : Function.Injective (fun w : Slice b=>w.val i) := by
  intro v w eq
  have E : (v.val i).val=(w.val i).val := congrArg Fin.val eq
  have L := slice_coord b v i
  have R := slice_coord b w i
  have same : level v.val=level w.val := by omega
  apply Subtype.ext
  funext j
  apply Fin.ext
  rw [←slice_coord b v j,←slice_coord b w j,same]

omit [Nonempty I] in
theorem boundary_card (n : I→ℕ) :
    Fintype.card (Boundary n) ≤ ∑ i,∏ j∈univ.erase i,n j := by
  classical
  let f (b : Boundary n) := b.prop.choose
  let save (b : Boundary n) : Σ i : I, (j : ↥(univ.erase i))→Fin (n j) := ⟨f b,fun j=>b.val j⟩
  have inj : Function.Injective save := by
    intro b c eq
    have col : f b=f c := congrArg Sigma.fst eq
    apply Subtype.ext
    funext i
    by_cases same : i=f b
    · have hb := b.prop.choose_spec
      have hc := c.prop.choose_spec
      apply Fin.ext
      change (b.val (f b)).val=0 at hb
      change (c.val (f c)).val=0 at hc
      rw [same,hb,col,hc]
    · have off : i≠f c := col ▸ same
      let readAt (x : Σ i : I, (j : ↥(univ.erase i))→Fin (n j)) : ℕ :=
        if h : i≠x.1 then (x.2 ⟨i,by simp [h]⟩).val else 0
      have E := congrArg readAt eq
      change (if h : i≠f b then (b.val i).val else 0) = (if h : i≠f c then (c.val i).val else 0) at E
      exact Fin.ext (by simpa [same,off] using E)
  apply (Fintype.card_le_of_injective _ inj).trans_eq
  simp only [Fintype.card_sigma,Fintype.card_pi,Fintype.card_fin]
  exact sum_congr rfl fun i _=>prod_attach (univ.erase i) n

theorem slice_count (n : I→ℕ) : (∑ b : Boundary n,Fintype.card (Slice b))=∏i,n i := by
  have eq := Fintype.card_congr (Equiv.sigmaFiberEquiv (base (n:=n)))
  simpa only [Fintype.card_sigma,Fintype.card_pi,Fintype.card_fin] using eq
end
end BoxDichotomy.Diagonal
