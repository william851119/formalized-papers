import BrownErdosSos.NibbleMarginals

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X]

theorem cavity_busy (H : Factors X I) (Ω : Coins X) (r x : X) (i : I) (mode : H.resource i=false) (root : r∈H.scope i)
    {q : ℕ} (time : q<Ω.horizon) (far : r∉(H.drop i).ball q {x}) {z : ℝ}
    (marginal : Ω.Pr (fun w=>x∈roll H w q)≤z) :
    Ω.Pr (busy (H.cut r) q x) ≤ z+Ω.bid+(q*Ω.bid)^(H.scope i).card := by
  have bound := prob_add_error (E:=Ω.space) (p:=Ω.rate) (fun c _=>Ω.valid c)
    (busy (H.cut r) q x) (busy H q x) (fun w=>∀v∈H.scope i,ever w q v) (by
      intro w _ hit
      by_cases all : ∀v∈H.scope i,ever w q v
      · exact Or.inr all
      left
      push Not at all
      obtain ⟨s,hs,never⟩ := all
      have eq := H.run_drop i mode s hs (heads w false) (heads w true) q (fun j hj h=>never ⟨j,hj,h⟩)
      rcases hit with prior|now
      · apply Or.inl
        rw [roll,eq]
        exact (H.cavity_child r i mode root q far _ _).mp prior
      · exact Or.inr now)
  exact bound.trans (add_le_add (busy_probability H Ω time x marginal) (Ω.all_ever_probability time.le _))

/-- On the two sides of a deleted conflict, the histories of the other candidates
are independent. A discrepancy from the original run requires all members to bid. -/
theorem safe_conflict (H : Factors X I) (Ω : Coins X) {r : X} (hr : r∈H.edges) {q T : ℕ}
    (time : q<Ω.horizon) (qt : q≤T) (sep : H.separated T) {i : I} (hi : i∈H.incident r)
    (mode : H.resource i=false) {z : ℝ} (marginal : ∀x∈(H.scope i).erase r,Ω.Pr (fun w=>x∈roll H w q)≤z) :
    1-(z+Ω.bid+(q*Ω.bid)^(H.scope i).card)^((H.scope i).erase r).card ≤ Ω.Pr (safe H r q i) := by
  let U := (H.scope i).erase r
  let D (x : X) := sites (q+1) ((H.cut r).ball q {x})
  obtain ⟨apart,far⟩ := (sep r hr q qt).2 i hi mode
  have ind := prob_independent Ω.space Ω.rate U D (busy (H.cut r) q)
    (fun _ _=>sites_mono time (subset_univ _)) (fun x _=>busy_reads (H.cut r) q x)
    (fun x hx y hy ne=>sites_disjoint _ (apart hx hy ne))
  have eq (w : Finset (Coin X)) : (¬safe H r q i w) ↔ ∀x∈U,busy (H.cut r) q x w := by
    simp only [safe,Factors.ready,mode,Bool.false_eq_true,if_false,not_not]
    exact ⟨fun h x hx=>mem_union.mp (h hx),fun h _ hx=>mem_union.mpr (h _ hx)⟩
  have upper : Ω.Pr (fun w=>¬safe H r q i w)≤(z+Ω.bid+(q*Ω.bid)^(H.scope i).card)^U.card := by
    rw [Coins.Pr,prob_congr _ _ (fun w _=>eq w),ind,←prod_const]
    exact prod_le_prod (fun x _=>prob_nonneg (fun c _=>Ω.valid c) _)
      (fun x hx=>cavity_busy H Ω r x i mode (mem_filter.mp hi).2 time (far x hx) (marginal x hx))
  rw [Coins.Pr,prob_complement] at upper
  change 1-prob Ω.space Ω.rate (safe H r q i)≤_ at upper
  change 1-_≤prob Ω.space Ω.rate (safe H r q i)
  linarith

theorem incident_independence (H : Factors X I) (Ω : Coins X) {r : X} (hr : r∈H.edges) {q T : ℕ}
    (time : q<Ω.horizon) (qt : q≤T) (sep : H.separated T) :
    Ω.Pr (fun w=>∀i∈H.incident r,safe H r q i w)=∏i∈H.incident r,Ω.Pr (safe H r q i) := by
  exact prob_independent Ω.space Ω.rate _ (fun i=>sites (q+1) ((H.cut r).ball q ((H.scope i).erase r)))
    (safe H r q) (fun _ _=>sites_mono time (subset_univ _)) (fun i _=>safe_reads H q r i)
    (fun _ hi _ hj ne=>sites_disjoint _ ((sep r hr q qt).1 hi hj ne))

omit [Fintype X] in
theorem Factors.cut_ball_off (H : Factors X I) (r : X) (q : ℕ) {U : Finset X} (hr : r∉U) : r∉(H.cut r).ball q U := by
  induction q generalizing U with
  | zero => exact hr
  | succ q ih =>
    apply ih
    intro h
    rcases mem_union.mp h with u|extra
    · exact hr u
    obtain ⟨i,_,hs⟩ := mem_biUnion.mp extra
    exact notMem_erase r (H.scope i) hs

end
end BrownErdosSos.Nibble
