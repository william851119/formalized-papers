import BoxDichotomy.DiagonalGrid
import Mathlib.Tactic.Linarith

namespace BoxDichotomy.Diagonal
open Finset
open scoped Classical
noncomputable section
variable {I H : Type*} [Fintype I] [Nonempty I] {n : I→ℕ}

/-- Data after sorting the distinct fixed coordinates in the first parts.
Their free intervals in the last coordinate give the vertical segments. -/
structure Axes (I H : Type*) (n : I→ℕ) where
  axis : (i:I)→Fin (n i)→ℝ
  sorted : ∀i,Monotone (axis i)
  bot : (i:I)→Fin (n i)→ℝ
  top : (i:I)→Fin (n i)→ℝ
  common : ∀ w : Grid n, ∃ y : ℝ,∀i,bot i (w i)≤y ∧ y≤top i (w i)
  lo : H→I→ℝ
  hi : H→I→ℝ
  height : H→ℝ

namespace Axes
variable (A : Axes I H n)

def hitsAxes (h : H) (w : Grid n) :=
  ∀i,A.lo h i≤A.axis i (w i) ∧ A.axis i (w i)≤A.hi h i

def Inc (h : H) (w : Grid n) := A.hitsAxes h w ∧
  ∀i,A.bot i (w i)≤A.height h ∧ A.height h≤A.top i (w i)

def bottom (w : Grid n) := univ.sup' univ_nonempty (fun i=>A.bot i (w i))
def topEnd (w : Grid n) := univ.inf' univ_nonempty (fun i=>A.top i (w i))

theorem vertical_valid (w : Grid n) : A.bottom w≤A.topEnd w := by
  obtain ⟨y,hy⟩ := A.common w
  exact (sup'_le _ _ fun i _=>(hy i).1).trans (le_inf' _ _ fun i _=>(hy i).2)

def occupied (b : Boundary n) (h : H) :=
  (univ.filter fun w : Slice b=>A.hitsAxes h w.val).image (fun w=>level w.val)

def start (b : Boundary n) (h : H) : ℝ :=
  if live : (A.occupied b h).Nonempty then ((A.occupied b h).min' live:ℝ) else -1
def stop (b : Boundary n) (h : H) : ℝ :=
  if live : (A.occupied b h).Nonempty then ((A.occupied b h).max' live:ℝ) else -1

theorem horizontal_valid (b : Boundary n) (h : H) : A.start b h≤A.stop b h := by
  unfold start stop
  split <;> simp_all [min'_le_max']

private theorem occupied_iff (b : Boundary n) (h : H) (j : ℕ) :
    j∈A.occupied b h ↔ ∃w : Slice b,A.hitsAxes h w.val ∧ level w.val=j := by simp [occupied]

theorem horizontal_iff (b : Boundary n) (h : H) (w : Slice b) :
    A.start b h≤(level w.val:ℝ) ∧ (level w.val:ℝ)≤A.stop b h ↔ A.hitsAxes h w.val := by
  by_cases live : (A.occupied b h).Nonempty
  · simp only [start,stop,dif_pos live,Nat.cast_le]
    constructor
    · rintro ⟨lo,hi⟩
      obtain ⟨a,ha,ea⟩ := (A.occupied_iff ..).mp (min'_mem _ live)
      obtain ⟨c,hc,ec⟩ := (A.occupied_iff ..).mp (max'_mem _ live)
      intro i
      exact ⟨(ha i).1.trans (A.sorted i (slice_coord_mono (ea.trans_le lo) i)),
        (A.sorted i (slice_coord_mono (hi.trans_eq ec.symm) i)).trans (hc i).2⟩
    · intro hw
      have mem := (A.occupied_iff b h _).mpr ⟨w,hw,rfl⟩
      exact ⟨min'_le _ _ mem,le_max' _ _ mem⟩
  · have off : ¬A.hitsAxes h w.val := fun hit=>live ⟨_,(A.occupied_iff ..).mpr ⟨w,hit,rfl⟩⟩
    simp [start,stop,live,off,show ¬(level w.val:ℝ)≤-1 by linarith [Nat.cast_nonneg (α:=ℝ) (level w.val)]]

theorem crossing_iff (b : Boundary n) (h : H) (w : Slice b) :
    (A.start b h≤level w.val ∧ (level w.val:ℝ)≤A.stop b h ∧
      A.bottom w.val≤A.height h ∧ A.height h≤A.topEnd w.val) ↔ A.Inc h w.val := by
  unfold Inc
  rw [←A.horizontal_iff b h w,bottom,topEnd,sup'_le_iff,le_inf'_iff]
  simp only [mem_univ,true_implies]
  constructor <;> intro z
  · exact ⟨⟨z.1,z.2.1⟩,fun i=>⟨z.2.2.1 i,z.2.2.2 i⟩⟩
  · exact ⟨z.1.1,z.1.2,fun i=>(z.2 i).1,fun i=>(z.2 i).2⟩
end Axes
end
end BoxDichotomy.Diagonal
