import BoxDichotomy.IntervalMain
namespace BoxDichotomy
open Finset Intervals
open scoped Classical
noncomputable section
variable {D P : Type*} [Subsingleton D] [Nonempty D] [Fintype P]
variable {V : P→Type*} [∀i,Fintype (V i)]

def lineSystem (B : Family D V) : System P V where
  lo i v := (B i v).lo (Classical.arbitrary D)
  hi i v := (B i v).hi (Classical.arbitrary D)
  valid i v := (B i v).valid _

omit [Fintype P] [∀i,Fintype (V i)] in
theorem line_edge (B : Family D V) (v : ∀i,V i) : Edge B v ↔ (lineSystem B).meets v := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨x (Classical.arbitrary D),fun i=>h i _⟩
  · rintro ⟨x,h⟩; refine ⟨fun _=>x,fun i d=>?_⟩
    obtain rfl := Subsingleton.elim d (Classical.arbitrary D)
    exact h i

theorem line_count (B : Family D V) : edgeCount B=(lineSystem B).number := by
  have eq := Fintype.card_congr (Equiv.subtypeEquivRight (line_edge B))
  simpa only [edgeCount,Intervals.System.number,Intervals.System.Choice,Fintype.card_subtype] using eq

/-- Proposition A.3. The intersections from the first r−1 parts become a
multiset of intervals. The two-part bound and induction give the factor 4 at each step. -/
theorem propositionA_3 {B : Family D V} {t : ℕ} (hd : 2≤Fintype.card P)
    (ht : 2≤t) (pos : ∀i,0<Fintype.card (V i)) (free : Free B t) :
    edgeCount B<4^(Fintype.card P-1)*g t (fun i=>Fintype.card (V i)) := by
  rw [line_count]
  apply (lineSystem B).positive_bound (Fintype.card_pos_iff.mp (by omega)) (by omega) pos
  rintro ⟨S,sc,all⟩
  exact free ⟨S,sc,fun v h=>(line_edge B v).mpr (all v h)⟩

variable [Fintype D] {t : ℕ}

/-- Lemma 4.7 for the paper's positive size vectors. Coordinates collapsed
to points are included among the closed intervals in Proposition A.3. -/
theorem theorem4_7_strict (hd : 2≤Fintype.card P) (ht : 2≤t) (F : P→Finset D)
    (n : P→ℕ) (pos : ∀i,0<n i) : z F n t<4^(Fintype.card P-1)*g t n := by
  have positive : 0<4^(Fintype.card P-1)*g t n :=
    letI : Nonempty P := Fintype.card_pos_iff.mp (by omega)
    Nat.mul_pos (Nat.pow_pos (by decide)) (Intervals.System.g_pos _ pos (by omega))
  have upper : z F n t≤4^(Fintype.card P-1)*g t n-1 := by
    apply z_le
    intro B _ free
    have h := propositionA_3 hd ht (V:=fun i=>Fin (n i)) (by simpa only [Fintype.card_fin] using pos) free
    simp only [Fintype.card_fin] at h
    exact Nat.le_pred_of_lt h
  omega

/-- The non-strict one-dimensional bound also handles empty parts in slices. -/
theorem theorem4_7 (hd : 2≤Fintype.card P) (ht : 2≤t) (F : P→Finset D) (n : P→ℕ) :
    z F n t≤4^(Fintype.card P-1)*g t n := by
  by_cases pos : ∀i,0<n i
  · exact (theorem4_7_strict hd ht F n pos).le
  · push Not at pos
    obtain ⟨i,zero⟩ := pos
    apply z_le
    intro B _ _
    have no : IsEmpty ((i:P)→Fin (n i)) := ⟨fun v=>by have h := (v i).isLt; omega⟩
    simp [edgeCount,Finset.univ_eq_empty]
end
end BoxDichotomy
