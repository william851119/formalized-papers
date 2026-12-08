import BoxDichotomy.DigitLines
import BoxDichotomy.Basic

namespace BoxDichotomy

/-- Integer coordinates with exclusive upper endpoints. Doubling all coordinates
turns each such rectangle into a closed full box without changing incidences. -/
structure Grid (P R : Type*) where
  point : P → Bool → ℕ
  start : R → Bool → ℕ
  stop : R → Bool → ℕ
  proper : ∀ r b,start r b < stop r b

def Grid.Hit {P R : Type*} (G : Grid P R) (p : P) (r : R) :=
  ∀ b,G.start r b≤G.point p b ∧ G.point p b<G.stop r b

namespace DigitLines
variable {h : ℕ}

def reverseWord (w : Word h) : Word h := w ∘ Fin.rev

def anchor (s : Line h) : Word h := s.1.insertNth 0 s.2

def grid (h : ℕ) : Grid (Word h) (Line h) where
  point w b := code (h+1) (if b then reverseWord w else w)
  start s b :=
    let d := (h+1)^(if b then s.1.rev.val+1 else s.1.val+1)
    code (h+1) (if b then reverseWord (anchor s) else anchor s)/d*d
  stop s b :=
    let d := (h+1)^(if b then s.1.rev.val+1 else s.1.val+1)
    (code (h+1) (if b then reverseWord (anchor s) else anchor s)/d+1)*d
  proper s b := by
    dsimp only
    rw [Nat.add_mul,one_mul]
    exact Nat.lt_add_of_pos_right (pow_pos (Nat.succ_pos _) _)

private theorem interval_iff {v x d : ℕ} (hd : 0<d) :
    v/d*d ≤ x ∧ x < (v/d+1)*d ↔ x/d=v/d := by
  rw [←Nat.le_div_iff_mul_le hd,←Nat.div_lt_iff_lt_mul hd]
  omega

theorem hit_grid (w : Word h) (s : Line h) : (grid h).Hit w s ↔ hits w s := by
  let v := anchor s
  have eq (b : Bool) : (grid h).start s b≤(grid h).point w b ∧
      (grid h).point w b<(grid h).stop s b ↔
      ∀i:Fin (h+1), (if b then s.1.rev.val+1 else s.1.val+1) ≤ i.val →
        (if b then reverseWord w else w) i = (if b then reverseWord v else v) i := by
    exact (interval_iff (pow_pos (Nat.succ_pos _) _)).trans (same_block (by omega) ..)
  have off : (∀ i, i≠s.1→w i=v i) ↔ hits w s := by
    constructor
    · intro agree j
      exact (agree _ (Fin.succAbove_ne _ _)).trans (Fin.insertNth_apply_succAbove ..)
    · intro hit i ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
      exact (hit j).trans (by simp [v,anchor])
  rw [←off]
  constructor
  · intro geom i ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have ok := (eq true).mp (geom true) i.rev (by
        simp only [ite_true,Fin.val_rev]
        have bounds := i.isLt
        have bounds' := s.1.isLt
        change i.val<s.1.val at lt
        omega)
      simpa [reverseWord] using ok
    · exact (eq false).mp (geom false) i (by exact gt)
  · intro hit b
    apply (eq b).mpr
    cases b with
    | false => exact fun i hi=>hit i (by intro e; subst i; simp at hi)
    | true =>
      intro i hi
      apply hit i.rev
      intro e
      have eq' : i=s.1.rev := by simpa using congrArg Fin.rev e
      subst i
      simp at hi

theorem grid_cap (w : Word h) (b : Bool) : (grid h).point w b < (h+1)^(h+1) := code_lt _

end DigitLines
end BoxDichotomy
