import BrownErdosSos.NibbleOpportunity

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X]

/-- Strictly earlier rounds and the current proposal coins. -/
def seen (X : Type*) [Fintype X] (q : ℕ) : Finset (Coin X) :=
  (sites (q+1) (univ : Finset X)).filter (fun c=>c.1<q ∨ c.2.1=false)

@[simp] theorem mem_seen (q s : ℕ) (b : Bool) (x : X) :
    (s,b,x)∈seen X q ↔ s<q ∨ (s=q ∧ b=false) := by
  cases b <;> simp [seen] <;> omega

theorem old_reads (H : Factors X I) (q : ℕ) (r : X) : Reads (seen X q) (fun w=>r∈roll H w q) := by
  apply (roll_reads H q r).mono
  rintro ⟨s,b,x⟩ mem
  exact (mem_seen ..).mpr (.inl ((mem_sites ..).mp mem).1)

theorem opportunity_reads (H : Factors X I) (q : ℕ) (r : X) : Reads (seen X q) (opportunity H q r) := by
  intro w w' eq
  have past : roll H w q = roll H w' q := by ext x; exact old_reads H q x w w' eq
  have now : heads w false q=heads w' false q := by
    ext x
    apply (heads_reads false q x).mono _ w w' eq
    exact singleton_subset_iff.mpr ((mem_seen ..).mpr (.inr ⟨rfl,rfl⟩))
  simp only [opportunity,past,now]

theorem seen_subset (Ω : Coins X) {q : ℕ} (time : q<Ω.horizon) : seen X q⊆Ω.space :=
  (filter_subset ..).trans (sites_mono time Subset.rfl)

theorem prob_disjoint_add {Y : Type*} (E : Finset Y) (p : Y→ℝ) (A B : Finset Y→Prop)
    (dis : ∀w,A w→¬B w) : prob E p (fun w=>A w∨B w)=prob E p A+prob E p B := by
  simp only [prob,←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases a : A w <;> by_cases b : B w <;> simp_all

theorem damped_step (H : Factors X I) (Ω : Coins X) {q : ℕ} (time : q<Ω.horizon) (r : X) :
    Ω.Pr (fun w=>r∈roll H w (q+1))=Ω.Pr (fun w=>r∈roll H w q)+Ω.Pr (opportunity H q r)*Ω.rate (q,true,r) := by
  let A (w : Finset (Coin X)) := r∈roll H w q
  let B (w : Finset (Coin X)) := opportunity H q r w ∧ r∈heads w true q
  have eq : Ω.Pr (fun w=>r∈roll H w (q+1))=Ω.Pr (fun w=>A w ∨ B w) := by
    apply prob_congr
    intro w _
    change r∈H.step (roll H w q) _ _ ↔ _
    rw [H.mem_step]; simp only [B,A,opportunity]; tauto
  have dis (w : Finset (Coin X)) (h : A w) : ¬B w := fun t=>t.1.2.1 h
  have pair := prob_pair Ω.rate (seen_subset Ω time)
    (singleton_subset_iff.mpr ((mem_sites ..).mpr ⟨time,mem_univ r⟩)) (show Disjoint (seen X q) {(q,true,r)} by simp)
    _ _ (opportunity_reads H q r) (heads_reads true q r)
  change Ω.Pr B=Ω.Pr (opportunity H q r)*Ω.Pr (fun w=>r∈heads w true q) at pair
  rw [Ω.head_probability time] at pair
  rw [eq,show Ω.Pr (fun w=>A w∨B w)=Ω.Pr A+Ω.Pr B from prob_disjoint_add _ _ _ _ dis,pair]

/-- Change all current damping rates at once, keeping every previous round intact. -/
def Coins.adjust (Ω : Coins X) (q : ℕ) (f : X→ℝ) (valid : ∀x,0≤f x ∧ f x≤1) : Coins X where
  horizon := Ω.horizon
  rate c := if c.1=q ∧ c.2.1=true then f c.2.2 else Ω.rate c
  valid c := by split <;> first | exact valid _ | exact Ω.valid _
  bid := Ω.bid
  bids s x := by simp [Ω.bids]

theorem Coins.adjust_prob (Ω : Coins X) {q : ℕ} (time : q<Ω.horizon) (f : X→ℝ) (valid : ∀x,0≤f x ∧ f x≤1)
    (A : Finset (Coin X)→Prop) (read : Reads (seen X q) A) : (Ω.adjust q f valid).Pr A=Ω.Pr A := by
  letI : DecidableEq (Coin X) := fun a b=>Classical.propDecidable (a=b)
  rw [Pr,Pr,prob_restrict _ (seen_subset (Ω.adjust q f valid) time) A read,prob_restrict _ (seen_subset Ω time) A read]
  have same (c : Coin X) (hc : c∈seen X q) : (Ω.adjust q f valid).rate c=Ω.rate c := by
    obtain ⟨s,b,x⟩ := c
    have h := (mem_seen ..).mp hc
    simp only [adjust,ite_eq_right_iff]
    rintro ⟨rfl,rfl⟩
    simp at h
  apply sum_congr rfl
  intro T ht
  have sub := mem_powerset.mp ht
  by_cases a : A T
  · simp only [a,if_true,weight]
    congr 1
    · exact prod_congr rfl (fun c h=>same c (sub h))
    · apply prod_congr rfl
      intro c h
      exact congrArg (1-·) (same c (mem_sdiff.mp h).1)
  · simp [a]

end
end BrownErdosSos.Nibble
