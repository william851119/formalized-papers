import BoxDichotomy.CoverAxes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace BoxDichotomy
open Finset Real
open scoped Classical
noncomputable section

def Meet {D : Type*} (a b : Box D) : Prop := ∃z,a.Contains z ∧ b.Contains z

theorem meet_iff {D : Type*} (a b : Box D) : Meet a b ↔ ∀i,a.lo i≤b.hi i ∧ b.lo i≤a.hi i := by
  constructor
  · rintro ⟨x,h,k⟩ i
    exact ⟨(h i).1.trans (k i).2,(k i).1.trans (h i).2⟩
  · intro h
    exact ⟨fun i=>max (a.lo i) (b.lo i),fun i=>⟨le_max_left ..,max_le (a.valid i) (h i).2⟩,
      fun i=>⟨le_max_right ..,max_le (h i).1 (b.valid i)⟩⟩

namespace Cover

/-- A natural bound usable with the integer divide-and-conquer recurrences. -/
def countBound (d b : ℕ) := 5*b*sizeFactor d (Nat.log 2 (2*b+1)+1)

private theorem quotient_bound {n b : ℕ} (hb : 0<b) (fit : b≤n) :
    0<n/b ∧ n≤2*b*(n/b) := by
  have pos := Nat.div_pos fit hb
  have high := Nat.lt_mul_div_succ n hb
  rw [Nat.mul_succ] at high
  exact ⟨pos,by nlinarith [Nat.mul_le_mul_left b pos]⟩

/-- The cover uses floors for the partial block widths. It applies before perturbation
and allows arbitrary coincident endpoints and repeated labels. -/
theorem box_cover {D X Y : Type*} [Fintype D] [Fintype X] [Fintype Y] (A : X→Box D) (B : Y→Box D)
    {b : ℕ} (hb : 0<b) (bx : b≤Fintype.card X) (by' : b≤Fintype.card Y) :
    ∃C : Certificate (fun x y=>Meet (A x) (B y)) (Fintype.card X/b) (Fintype.card Y/b),
      C.tiles.card ≤ countBound (Fintype.card D) b := by
  let n := Fintype.card X
  let m := Fintype.card Y
  let p := n/b
  let q := m/b
  let H := Nat.log 2 (2*b+1)+1
  obtain ⟨hp,ns⟩ := quotient_bound hb bx
  obtain ⟨hq,ms⟩ := quotient_bound hb by'
  have divX : n/p≤2*b := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using ns : n≤p*(2*b))
  have divY : m/q≤2*b := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using ms : m≤q*(2*b))
  have heightX : height n p≤H := Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right divX 1)) 1
  have heightY : height m q≤H := Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right divY 1)) 1
  let axes := (univ : Finset D).toList
  have ident : (fun x y=>Meet (A x) (B y))=test A B axes := by
    funext x y
    apply propext
    rw [meet_iff]
    simp [test,axes]
  rw [ident]
  obtain ⟨C,hC⟩ := all_axes axes A B p q H hp hq heightX heightY
  refine ⟨C,?_⟩
  have wt : weight p q n m ≤ 5*b*(p*q) := by
    have a := Nat.mul_le_mul_right q ns
    have c := Nat.mul_le_mul_right p ms
    have one : p*q ≤ b*(p*q) := Nat.le_mul_of_pos_left _ hb
    dsimp only [weight]
    change n*q≤2*b*p*q at a
    change m*p≤2*b*q*p at c
    nlinarith only [a,c,one]
  have cnt := hC.trans (Nat.mul_le_mul_left _ wt)
  have len : axes.length=Fintype.card D := by simp [axes]
  rw [len] at cnt
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hp hq)).mp
  change C.tiles.card*(p*q)≤(5*b*sizeFactor (Fintype.card D) H)*(p*q)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using cnt

/-- Convert the tree height to the logarithmic size bound in the paper. -/
theorem countBound_le (d : ℕ) {b : ℕ} (hb : 2≤b) :
    (countBound d b:ℝ) ≤ (5*(32:ℝ)^d*10^(d-1)) * b*(log b)^(d-1) := by
  have b2 : (2:ℝ)≤b := by exact_mod_cast hb
  have bp : 0<(b:ℝ) := by linarith
  have l2 : 1/2≤log 2 := by linarith [log_two_gt_d9]
  have lb : log 2≤log b := log_le_log (by norm_num) b2
  let h := Nat.log 2 (2*b+1)
  have pow : 2^h≤b^3 := (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)).trans (by
    nlinarith [Nat.mul_le_mul_right b hb,Nat.mul_le_mul_right (b*b) hb])
  have rpow : (2:ℝ)^h ≤ (b:ℝ)^3 := by exact_mod_cast pow
  have l := log_le_log (by positivity) rpow
  rw [Real.log_pow,Real.log_pow] at l
  have hei : (h:ℝ)+1+1≤10*log b := by
    norm_num at l
    have low : (h:ℝ)*(1/2)≤h*log 2 := mul_le_mul_of_nonneg_left l2 (by positivity)
    linarith
  unfold countBound sizeFactor
  push_cast
  change 5*(b:ℝ)*(32^d*((h:ℝ)+1+1)^(d-1)) ≤ _
  have powle := pow_le_pow_left₀ (show 0≤(h:ℝ)+1+1 by positivity) hei (d-1)
  calc _ ≤ 5*(b:ℝ)*(32^d*(10*log b)^(d-1)) := by gcongr
       _ = _ := by rw [mul_pow]; ring

end Cover

/-- Lemma 4.5 of the paper. For b=1 a single partial biclique covers the graph; the displayed
bound with the unmodified logarithm starts at b=2. The integer form is Cover.box_cover. -/
theorem lemma4_5 {D : Type*} [Fintype D] : ∃K : ℝ,0<K ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (A : X→Box D) (B : Y→Box D) {b : ℕ}, 2≤b → b≤Fintype.card X → b≤Fintype.card Y →
    ∃C : Cover.Certificate (fun x y=>Meet (A x) (B y)) (Fintype.card X/b) (Fintype.card Y/b),
      (C.tiles.card:ℝ) ≤ K*b*(log b)^(Fintype.card D-1) := by
  refine ⟨5*(32:ℝ)^(Fintype.card D)*10^(Fintype.card D-1),by positivity,?_⟩
  intro X Y _ _ A B b large fit fit'
  obtain ⟨C,h⟩ := Cover.box_cover A B (by omega : 0<b) fit fit'
  exact ⟨C,(Nat.cast_le.mpr h).trans (Cover.countBound_le _ large)⟩

end
end BoxDichotomy
