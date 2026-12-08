import TightJoints.RecordedTests

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ}
    {C : Configuration K P L d}

/-- Before a stopping time the visited orders at each joint form precisely
the first segment of length equal to the visit count. -/
theorem stage_lt_iff_order {n : ℕ} {w : P→ℝ} (positive : ∀p,0<w p) (o : P→ℕ)
    (p : P) (s : Fin (n+1)) (t : ℕ) :
    stage w o (p,s)<t ↔ s.val<visits n w o t p := by
  have inc := stage_increasing (n:=n) positive o p
  let A := univ.filter fun j : Fin (n+1) => stage w o (p,j)<t
  constructor
  · intro h
    have sub : Iic s⊆A := fun j hj => mem_filter.mpr
      ⟨mem_univ _,(inc.monotone (mem_Iic.mp hj)).trans_lt h⟩
    have le := card_le_card sub
    rw [Fin.card_Iic] at le
    exact le
  · intro h
    by_contra! no
    have sub : A⊆Iio s := by
      intro j hj
      apply mem_Iio.mpr
      by_contra! rev
      exact (not_lt_of_ge (no.trans (inc.monotone rev))) (mem_filter.mp hj).2
    have le := card_le_card sub
    rw [Fin.card_Iio] at le
    exact h.not_ge le

theorem stage_lt_full {n : ℕ} (w : P→ℝ) (o : P→ℕ) (a : Event P n) :
    stage w o a<(n+1)*Fintype.card P := by
  have b : stage w o a<Fintype.card (Event P n) := by
    change (univ.filter (fun b : Event P n => eventKey w o b<eventKey w o a)).card<_
    rw [←card_univ]
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩)
    intro eq
    have ha : a∈univ.filter (fun b : Event P n => eventKey w o b<eventKey w o a) := by rw [eq]; exact mem_univ a
    exact (lt_irrefl _) (mem_filter.mp ha).2
  simpa [Event,Nat.mul_comm] using b

theorem visits_full {n : ℕ} (w : P→ℝ) (o : P→ℕ) (p : P) :
    visits n w o ((n+1)*Fintype.card P) p=n+1 := by
  simp [visits,stage_lt_full]

/-- The finite stopping-time vanishing argument from Lemma 3.5, for the
actual recorded conditions and the priority timestamp used in Section 4. -/
theorem vanishes_recorded {n : ℕ} {w : P→ℝ} (positive : ∀p,0<w p)
    (o : P→ℕ) (t : ℕ) {f : Poly (Fin d) K} (degree : f.totalDegree≤n)
    (conditions : ∀p,∀a∈recordedTests C n w o p t,C.jet p a f=0) (q : P) :
    Vanishes (visits n w o t q) (C.point q) f := by
  classical
  let bad := ((univ : Finset P) ×ˢ boundedExponents d n).filter
    (fun b : P×Exponent d => b.2.degree<visits n w o t b.1 ∧ C.jet b.1 b.2 f≠0)
  have bmem (p : P) (a : Exponent d) : (p,a)∈bad ↔
      a.degree≤n ∧ a.degree<visits n w o t p ∧ C.jet p a f≠0 := by simp [bad]
  have vle (p : P) (s : ℕ) : visits n w o s p≤n+1 := by
    simpa [visits] using card_le_card (filter_subset (fun j : Fin (n+1) => stage w o (p,j)<s) univ)
  let rank (p : P) (a : Exponent d) := stage w o (p,(⟨min a.degree n,by omega⟩ : Fin (n+1)))
  have req (p : P) (a : Exponent d) (ha : a.degree≤n) :
      rank p a=stage w o (p,(⟨a.degree,by omega⟩ : Fin (n+1))) := by simp [rank,min_eq_left ha]
  apply (C.vanishes_iff_jets ..).mpr
  intro a early
  by_contra nz
  have le := vle q t
  have hs : bad.Nonempty := ⟨(q,a),(bmem ..).mpr ⟨by omega,early,nz⟩⟩
  obtain ⟨⟨p,b⟩,member,hmin⟩ := exists_min_image bad (fun u => rank u.1 u.2) hs
  obtain ⟨bd,bv,bnz⟩ := (bmem ..).mp member
  let u : Fin (n+1) := ⟨b.degree,by omega⟩
  let s := stage w o (p,u)
  have st : s<t := (stage_lt_iff_order positive o p u t).mpr bv
  have known (x : P) : Vanishes (visits n w o s x) (C.point x) f := by
    apply (C.vanishes_iff_jets ..).mpr
    intro c hc
    by_contra cnz
    have v := vle x s
    have cd : c.degree≤n := by omega
    let j : Fin (n+1) := ⟨c.degree,by omega⟩
    have js := (stage_lt_iff_order positive o x j s).mpr hc
    have jt := (stage_lt_iff_order positive o x j t).mp (js.trans st)
    have min := hmin (x,c) ((bmem ..).mpr ⟨cd,jt,cnz⟩)
    change rank p b≤rank x c at min
    rw [req p b bd,req x c cd] at min
    exact js.not_ge min
  by_cases lines : ∀i,(∑ x∈C.linePoints (C.pick p i),visits n w o s x)≤
      n+((C.linePoints (C.pick p i)).card-1)*(b.degree-b i)
  · exact bnz (conditions p b (mem_filter.mpr ⟨mem_boundedExponents.mpr bd,⟨u,rfl,st,lines⟩⟩))
  · push Not at lines
    obtain ⟨i,hi⟩ := lines
    exact bnz (C.jet_zero_of_line p b i _ degree known hi)

end
end TightJoints.Structural
