import EmptyBoxes.Padding
import Mathlib.Algebra.Order.Floor.Ring

namespace EmptyBoxes
open Finset
noncomputable section

/-- A circular open interval, given by any real lift of its starting point. -/
structure Arc where
  start : ℝ
  len : ℝ
  pos : 0 < len
  le_one : len ≤ 1

namespace Arc

def Contains (a : Arc) (y : ℝ) : Prop := ∃ k : ℤ, a.start < y+k ∧ y+k < a.start+a.len

theorem contains_fract (a : Arc) (y : ℝ) : a.Contains (Int.fract y) ↔ a.Contains y := by
  constructor
  · rintro ⟨k,h,h'⟩
    change a.start < (y-(⌊y⌋:ℝ))+k at h
    change (y-(⌊y⌋:ℝ))+k < a.start+a.len at h'
    refine ⟨k-⌊y⌋,?_,?_⟩ <;> rw [Int.cast_sub] <;> linarith
  · rintro ⟨k,h,h'⟩
    refine ⟨k+⌊y⌋,?_,?_⟩ <;> rw [Int.cast_add] <;> unfold Int.fract <;> linarith

/-- Fraction of the length retained when the cut is at offset (s) from the start. -/
def retained (a : Arc) (s : ℝ) : ℝ :=
  if s < a.len then max (s/a.len) (1-s/a.len) else 1

theorem retained_half (a : Arc) (s : ℝ) : 1/2 ≤ a.retained s := by
  unfold retained
  split <;> grind

theorem retained_le_one (a : Arc) {s : ℝ} (hs : 0 ≤ s) : a.retained s ≤ 1 := by
  unfold retained
  split
  · rename_i h
    exact max_le ((div_le_one a.pos).mpr h.le) (by linarith [div_nonneg hs a.pos.le])
  · rfl

def loss (a : Arc) (cut : ℝ) : ℝ := Real.log (a.retained (Int.fract (cut-a.start)))

/-- Cutting the circle at `cut` leaves an ordinary open interval of the
specified length. Strict containment treats the endpoints of the arc correctly. -/
theorem unwrap (a : Arc) (cut : ℝ) : ∃ l h : ℝ,
    0 ≤ l ∧ l < h ∧ h ≤ 1 ∧ h-l = a.len * a.retained (Int.fract (cut-a.start)) ∧
    ∀ y, l < y → y < h → a.Contains (y+cut) := by
  let s := Int.fract (cut-a.start)
  have hs : 0 ≤ s := Int.fract_nonneg _
  have hs' : s < 1 := Int.fract_lt_one _
  have lift : cut - (⌊cut-a.start⌋:ℝ) = a.start+s := by
    change _ = a.start + ((cut-a.start)-(⌊cut-a.start⌋:ℝ))
    ring
  have left (y : ℝ) (lo : 0 < y+s) (hi : y+s < a.len) : a.Contains (y+cut) := by
    refine ⟨-⌊cut-a.start⌋,?_,?_⟩ <;> push_cast <;> linarith
  have right (y : ℝ) (lo : 1 < y+s) (hi : y+s < 1+a.len) : a.Contains (y+cut) := by
    refine ⟨-⌊cut-a.start⌋-1,?_,?_⟩ <;> push_cast <;> linarith
  change ∃ l h : ℝ, 0≤l ∧ l<h ∧ h≤1 ∧ h-l = a.len*a.retained s ∧ _
  by_cases h : s < a.len
  · by_cases second : s/a.len ≤ 1-s/a.len
    · refine ⟨0, a.len-s, le_rfl, by linarith, by linarith [a.le_one], ?_,
        fun y lo hi => left y (by linarith) (by linarith)⟩
      rw [retained,if_pos h,max_eq_right second]
      field_simp [a.pos.ne']; ring
    · have s0 : 0 < s := by
        by_contra! e
        have := le_antisymm e hs
        simp [this] at second
      refine ⟨1-s,1,by linarith,by linarith,le_rfl,?_,
        fun y lo hi => right y (by linarith) (by linarith)⟩
      rw [retained,if_pos h,max_eq_left (le_of_not_ge second)]
      field_simp [a.pos.ne']; ring
  · refine ⟨1-s,1-s+a.len,by linarith,by linarith [a.pos],by linarith [le_of_not_gt h],?_,
        fun y lo hi => right y (by linarith) (by linarith)⟩
    rw [retained,if_neg h]; ring

end Arc

abbrev TorusBox (d : ℕ) := Fin d → Arc

namespace TorusBox

def vol {d : ℕ} (B : TorusBox d) := ∏ i, (B i).len
def Contains {d : ℕ} (B : TorusBox d) (x : Point d) := ∀ i, (B i).Contains (x i)
def EmptyOf {d : ℕ} (B : TorusBox d) (P : Finset (Point d)) := ∀ x ∈ P, ¬ B.Contains x

theorem volume_pos {d : ℕ} (B : TorusBox d) : 0 < B.vol := prod_pos fun i _ => (B i).pos
theorem volume_le_one {d : ℕ} (B : TorusBox d) : B.vol ≤ 1 :=
  prod_le_one (fun i _ => (B i).pos.le) (fun i _ => (B i).le_one)

theorem unwrap {d : ℕ} (B : TorusBox d) (cut : ℝ) :
    ∃ b : Box d, b.InUnit ∧ b.vol = B.vol * Real.exp (∑ i, (B i).loss cut) ∧
      ∀ y, b.Contains y → B.Contains (fun i => Int.fract (y i+cut)) := by
  choose lo hi hlo width hhi length incl using fun i => (B i).unwrap cut
  refine ⟨⟨lo,hi⟩, fun i => ⟨hlo i,width i,hhi i⟩, ?_,
    fun y hy i => ((B i).contains_fract _).mpr (incl i _ (hy i).1 (hy i).2)⟩
  simp only [Box.vol,length,Finset.prod_mul_distrib,vol,Real.exp_sum,Arc.loss]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Real.exp_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ((B i).retained_half _))]

end TorusBox

def torusPoint {d : ℕ} (x : Point d) := ∀ i, 0 ≤ x i ∧ x i < 1
def torusDispersion {d : ℕ} (P : Finset (Point d)) : ℝ :=
  sSup {v : ℝ | ∃ B : TorusBox d, B.EmptyOf P ∧ B.vol = v}
def minTorusDispersion (d n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ P : Finset (Point d), P.card=n ∧ (∀ x∈P, torusPoint x) ∧ torusDispersion P=v}

theorem torusVolume_le {d : ℕ} {P : Finset (Point d)} {B : TorusBox d} (h : B.EmptyOf P) :
    B.vol ≤ torusDispersion P := by
  refine le_csSup ⟨1,?_⟩ ⟨B,h,rfl⟩
  rintro _ ⟨B,_,rfl⟩
  exact B.volume_le_one

/-- The one-point circle case excluded from the corrected dimension range. -/
theorem one_dimensional_singleton : minTorusDispersion 1 1 = 1 := by
  let S := {v : ℝ | ∃ P : Finset (Point 1), P.card=1 ∧ (∀ x∈P,torusPoint x) ∧ torusDispersion P=v}
  have exact_one (p : Point 1) : torusDispersion {p} = 1 := by
    let B : TorusBox 1 := fun i => ⟨p i,1,zero_lt_one,le_rfl⟩
    have emp : B.EmptyOf {p} := by
      intro q hq hin
      have eq := mem_singleton.mp hq
      subst q
      obtain ⟨k,h,h'⟩ := hin 0
      change p 0 < p 0+(k:ℝ) at h
      change p 0+(k:ℝ)<p 0+1 at h'
      have pos : 0<k := by exact_mod_cast (show 0<(k:ℝ) by linarith)
      have lt : k<1 := by exact_mod_cast (show (k:ℝ)<1 by linarith)
      omega
    have vol : B.vol = 1 := by simp [TorusBox.vol,B]
    refine le_antisymm ?_ (vol ▸ torusVolume_le emp)
    unfold torusDispersion
    refine csSup_le ?_ ?_
    · exact ⟨B.vol,B,emp,rfl⟩
    rintro _ ⟨B,_,rfl⟩
    exact B.volume_le_one
  have s : S = {1} := by
    ext v
    constructor
    · rintro ⟨P,sz,_,rfl⟩
      obtain ⟨p,rfl⟩ := card_eq_one.mp sz
      exact exact_one p
    · rintro (rfl : v=1)
      exact ⟨{0},card_singleton _,by simp [torusPoint],exact_one _⟩
  change sInf S = 1
  simp [s]

end
end EmptyBoxes
