import BrownErdosSos.NibbleCavity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*}

theorem reads_agree (U : Finset X) (A : Finset X→Prop) : Reads U A ↔ ∀T T',agrees U T T' → (A T↔A T') := by
  constructor
  · intro read T T' same
    apply read
    ext x
    by_cases h : x∈U <;> simp [h,same x]
  · intro read T T' eq
    apply read
    intro x hx
    simpa [hx] using Finset.ext_iff.mp eq x

theorem prob_congr (E : Finset X) (p : X→ℝ) {A B : Finset X→Prop} (eq : ∀T⊆E,A T ↔ B T) :
    prob E p A=prob E p B := by
  apply sum_congr rfl
  intro T h
  simp only [eq T (mem_powerset.mp h)]

theorem prob_true (E : Finset X) (p : X→ℝ) : prob E p (fun _=>True)=1 := by simp [prob,prob_total]

theorem prob_complement (E : Finset X) (p : X→ℝ) (A : Finset X→Prop) :
    prob E p (fun T=>¬A T)=1-prob E p A := by
  apply eq_sub_iff_add_eq.mpr
  rw [←prob_total E p,prob,prob,←sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases h : A T <;> simp [h]

theorem prob_mono {E : Finset X} {p : X→ℝ} (hp : ∀x∈E,0≤p x ∧ p x≤1) {A B : Finset X→Prop}
    (inc : ∀T⊆E,A T→B T) : prob E p A≤prob E p B := by
  apply sum_le_sum
  intro T h
  have hn := weight_nonneg hp (mem_powerset.mp h)
  by_cases a : A T <;> by_cases b : B T <;> simp_all [mem_powerset]

theorem prob_singleton (E : Finset X) (p : X→ℝ) (x : X) (h : x∈E) : prob E p (fun T=>x∈T)=p x := by
  simpa only [singleton_subset_iff,prod_singleton] using prob_all E p {x} (singleton_subset_iff.mpr h)

theorem prob_add_error {E : Finset X} {p : X→ℝ} (hp : ∀x∈E,0≤p x ∧ p x≤1)
    (A B Bad : Finset X→Prop) (same : ∀T⊆E,A T→B T ∨ Bad T) :
    prob E p A ≤prob E p B+prob E p Bad := by
  have h := prob_union_le hp (univ : Finset Bool) (fun b T=>if b then B T else Bad T) A
    (by intro T h a; rcases same T h a with yes|no
        · exact ⟨true,mem_univ _,yes⟩
        · exact ⟨false,mem_univ _,no⟩)
  simpa [Fintype.sum_bool,add_comm] using h

abbrev Coin (X : Type*) := ℕ×Bool×X
def sites (q : ℕ) (U : Finset X) : Finset (Coin X) := range q ×ˢ (univ ×ˢ U)
@[simp] theorem mem_sites (q s : ℕ) (U : Finset X) (v : Bool) (x : X) :
    (s,v,x)∈sites q U ↔ s<q ∧ x∈U := by simp [sites]
theorem sites_mono {q t : ℕ} {U V : Finset X} (qt : q≤t) (uv : U⊆V) : sites q U⊆sites t V := by
  rintro ⟨s,b,x⟩ h
  rcases (mem_sites ..).mp h with ⟨time,hx⟩
  exact (mem_sites ..).mpr ⟨time.trans_le qt,uv hx⟩
theorem sites_disjoint (q : ℕ) {U V : Finset X} (dis : Disjoint U V) : Disjoint (sites q U) (sites q V) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨s,b,x⟩ h k
  exact Finset.disjoint_left.mp dis ((mem_sites ..).mp h).2 ((mem_sites ..).mp k).2

def heads (tape : Finset (Coin X)) (b : Bool) (s : ℕ) : Finset X :=
  (tape.filter (fun p=>p.1=s ∧ p.2.1=b)).image (fun p=>p.2.2)
@[simp] theorem mem_heads (w : Finset (Coin X)) (b : Bool) (s : ℕ) (x : X) : x∈heads w b s ↔ (s,b,x)∈w := by
  constructor
  · intro h
    obtain ⟨⟨t,v,y⟩,ht,rfl⟩ := mem_image.mp h
    obtain ⟨mem,rfl,rfl⟩ := mem_filter.mp ht
    exact mem
  · exact fun h=>mem_image.mpr ⟨(s,b,x),mem_filter.mpr ⟨h,rfl,rfl⟩,rfl⟩

def roll (H : Factors X I) (w : Finset (Coin X)) (q : ℕ) := H.run (heads w false) (heads w true) q

theorem heads_reads (b : Bool) (s : ℕ) (x : X) : Reads {(s,b,x)} (fun w=>x∈heads w b s) := by
  intro w w' eq
  have := Finset.ext_iff.mp eq (s,b,x)
  simpa using this

theorem rolls_agree (H : Factors X I) {q Q : ℕ} (time : q≤Q) (U : Finset X) {w w' : Finset (Coin X)}
    (eq : agrees (sites Q (H.ball q U)) w w') : agrees U (roll H w q) (roll H w' q) := by
  apply H.run_local
  all_goals
    intro s hs x hx
    simp only [mem_heads]
    exact eq _ ((mem_sites ..).mpr ⟨hs.trans_le time,hx⟩)

theorem roll_reads (H : Factors X I) (q : ℕ) (e : X) : Reads (sites q (H.ball q {e})) (fun w=>e∈roll H w q) :=
  (reads_agree ..).mpr (fun _ _ eq=>rolls_agree H le_rfl {e} eq e (mem_singleton_self _))

def ever (w : Finset (Coin X)) (q : ℕ) (e : X) := ∃s<q,e∈heads w false s

theorem ever_reads (q : ℕ) (e : X) : Reads (sites q {e}) (fun w=>ever w q e) := by
  intro w w' eq
  have same {s : ℕ} (hs : s<q) := (heads_reads false s e).mono
    (singleton_subset_iff.mpr ((mem_sites ..).mpr ⟨hs,mem_singleton_self _⟩)) w w' eq
  exact exists_congr (fun _=>and_congr_right (fun hs=>same hs))

theorem ever_prob (U : Finset X) {q Q : ℕ} (time : q≤Q) {e : X} (he : e∈U) (p : Coin X→ℝ)
    (hp : ∀x∈sites Q U,0≤p x ∧ p x≤1) (ρ : ℝ) (rate : ∀s<q,p (s,false,e)≤ρ) :
    prob (sites Q U) p (fun w=>ever w q e)≤q*ρ := by
  have cover := prob_union_le hp (range q) (fun s w=>e∈heads w false s) (fun w=>ever w q e)
    (fun _ _ ⟨s,lt,h⟩=>⟨s,mem_range.mpr lt,h⟩)
  apply cover.trans
  have each (s : ℕ) (hs : s∈range q) : prob (sites Q U) p (fun w=>e∈heads w false s)≤ρ := by
    simp only [mem_heads]
    rw [prob_singleton _ _ _ ((mem_sites ..).mpr ⟨(mem_range.mp hs).trans_le time,he⟩)]
    exact rate s (mem_range.mp hs)
  simpa using sum_le_card_nsmul _ _ _ each

end
end BrownErdosSos.Nibble
