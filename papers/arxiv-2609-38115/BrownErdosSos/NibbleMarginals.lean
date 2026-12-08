import BrownErdosSos.NibbleTape

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X]

/-- All randomness for a finite run. Proposal rates are constant while damping
rates may vary deterministically between labels and rounds. -/
structure Coins (X : Type*) where
  horizon : ℕ
  rate : Coin X→ℝ
  valid : ∀c,0≤rate c ∧ rate c≤1
  bid : ℝ
  bids : ∀s x,rate (s,false,x)=bid

def Coins.space (Ω : Coins X) := sites Ω.horizon (univ : Finset X)
def Coins.Pr (Ω : Coins X) (A : Finset (Coin X)→Prop) := prob Ω.space Ω.rate A

theorem Coins.head_probability (Ω : Coins X) {q : ℕ} (time : q<Ω.horizon) (b : Bool) (x : X) :
    Ω.Pr (fun w=>x∈heads w b q)=Ω.rate (q,b,x) := by
  simp only [Pr,mem_heads]
  exact prob_singleton _ _ _ ((mem_sites ..).mpr ⟨time,mem_univ _⟩)

theorem Coins.ever_probability (Ω : Coins X) {q : ℕ} (time : q≤Ω.horizon) (x : X) :
    Ω.Pr (fun w=>ever w q x)≤q*Ω.bid :=
  ever_prob _ time (mem_univ _) _ (fun c _=>Ω.valid c) _ (fun s _=>(Ω.bids s x).le)

theorem Coins.all_ever_probability (Ω : Coins X) {q : ℕ} (time : q≤Ω.horizon) (F : Finset X) :
    Ω.Pr (fun w=>∀x∈F,ever w q x)≤(q*Ω.bid)^F.card := by
  let U (x : X) := sites q {x}
  have sub (x : X) (_ : x∈F) : U x⊆Ω.space := sites_mono time (subset_univ _)
  have dis : (F : Set X).Pairwise (fun x y=>Disjoint (U x) (U y)) :=
    fun _ _ _ _ ne=>sites_disjoint _ (by simpa using ne)
  rw [Pr,prob_independent _ _ F U _ sub (fun x _=>ever_reads q x) dis,←prod_const]
  exact prod_le_prod (fun x _=>prob_nonneg (fun c _=>Ω.valid c) _) (fun x _=>Ω.ever_probability time x)

def busy (H : Factors X I) (q : ℕ) (e : X) (w : Finset (Coin X)) := e∈roll H w q ∨ e∈heads w false q
def safe (H : Factors X I) (r : X) (q : ℕ) (i : I) (w : Finset (Coin X)) :=
  H.ready i r (roll (H.cut r) w q∪heads w false q)

omit [Fintype X] in
theorem busy_reads (H : Factors X I) (q : ℕ) (x : X) :
    Reads (sites (q+1) (H.ball q {x})) (busy H q x) := by
  have A := (roll_reads H q x).mono (sites_mono (Nat.le_succ _) Subset.rfl)
  have B := (heads_reads false q x).mono (singleton_subset_iff.mpr
    ((mem_sites ..).mpr ⟨Nat.lt_succ_self q,H.self_ball q {x} (mem_singleton_self _)⟩))
  exact fun w w' eq=>or_congr (A w w' eq) (B w w' eq)

omit [Fintype X] in
theorem safe_reads (H : Factors X I) (q : ℕ) (r : X) (i : I) :
    Reads (sites (q+1) ((H.cut r).ball q ((H.scope i).erase r))) (safe H r q i) := by
  apply (reads_agree ..).mpr
  intro w w' eq
  let U := (H.scope i).erase r
  have A := rolls_agree (H.cut r) (Nat.le_succ q) U eq
  have B (x : X) (hx : x∈U) : x∈heads w false q ↔ x∈heads w' false q := by
    simp only [mem_heads]
    exact eq _ ((mem_sites ..).mpr ⟨Nat.lt_succ_self _,(H.cut r).self_ball q _ hx⟩)
  have same (x : X) (hx : x∈U) := or_congr (A x hx) (B x hx)
  cases h : H.resource i
  · simp only [safe,Factors.ready,h,Bool.false_eq_true,if_false]
    apply not_congr
    constructor <;> intro sub x hx
    · exact mem_union.mpr ((same x hx).mp (mem_union.mp (sub hx)))
    · exact mem_union.mpr ((same x hx).mpr (mem_union.mp (sub hx)))
  · simp only [safe,Factors.ready,h,if_true,Finset.disjoint_left,mem_union]
    constructor <;> intro dis x hx hh
    · exact dis hx ((same x hx).mpr hh)
    · exact dis hx ((same x hx).mp hh)

theorem busy_probability (H : Factors X I) (Ω : Coins X) {q : ℕ} (time : q<Ω.horizon) (x : X)
    {z : ℝ} (marginal : Ω.Pr (fun w=>x∈roll H w q)≤z) :
    Ω.Pr (busy H q x)≤z+Ω.bid := by
  have ub := prob_add_error (E:=Ω.space) (p:=Ω.rate) (fun x _=>Ω.valid x) (busy H q x)
    (fun w=>x∈roll H w q) (fun w=>x∈heads w false q) (fun _ _ h=>h)
  exact ub.trans (add_le_add marginal ((Ω.head_probability time false x).trans (Ω.bids q x)).le)

omit [Fintype X] in
theorem roll_cut_off (H : Factors X I) (q : ℕ) (r : X) {w : Finset (Coin X)} (off : ¬ever w q r) :
    roll (H.cut r) w q=roll H w q := by
  rw [roll,←H.run_cut]
  ext e
  apply H.run_local q {e} _ _ _ _ _ _ e (mem_singleton_self _)
  · intro s hs x _
    have no : r∉heads w false s := fun hit=>off ⟨s,hs,hit⟩
    simp only [erase_eq_of_notMem no]
  · exact fun _ _ _ _=>Iff.rfl

theorem safe_resource (H : Factors X I) (Ω : Coins X) {q : ℕ} (time : q<Ω.horizon)
    (r : X) {i : I} (mode : H.resource i=true) {z : ℝ} (marginal : ∀x∈(H.scope i).erase r,Ω.Pr (fun w=>x∈roll H w q)≤z) :
    1-(((H.scope i).erase r).card*(z+Ω.bid)+q*Ω.bid) ≤ Ω.Pr (safe H r q i) := by
  let U := (H.scope i).erase r
  let bad (w : Finset (Coin X)) := ∃x∈U,busy H q x w
  have loss := prob_add_error (E:=Ω.space) (p:=Ω.rate) (fun x _=>Ω.valid x) (fun w=>¬safe H r q i w)
    bad (fun w=>ever w q r) (by
      intro w _ h
      by_cases hit : ever w q r
      · exact Or.inr hit
      left
      rw [safe,Factors.ready,if_pos mode,Finset.not_disjoint_iff,roll_cut_off H q r hit] at h
      obtain ⟨x,hx,mem⟩ := h
      exact ⟨x,hx,mem_union.mp mem⟩)
  have union := prob_union_le (E:=Ω.space) (p:=Ω.rate) (fun x _=>Ω.valid x) U (busy H q) bad (fun _ _ h=>h)
  have ub : Ω.Pr bad ≤ U.card*(z+Ω.bid) := union.trans (by
    simpa [Coins.Pr,U] using sum_le_card_nsmul _ _ _ (fun x hx=>busy_probability H Ω time x (marginal x hx)))
  rw [prob_complement] at loss
  have err := Ω.ever_probability time.le r
  change 1-Ω.Pr (safe H r q i)≤Ω.Pr bad+Ω.Pr (fun w=>ever w q r) at loss
  linarith

end
end BrownErdosSos.Nibble
