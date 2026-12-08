import TightJoints.Structural.SeparatingPolynomial

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

omit [Fintype L] in
private theorem point_parameter (l : L) (q : C.linePoints l) :
    ∃ t : K, C.point q=linePoint (C.base l) (C.direction l) t := by
  obtain ⟨j,hj⟩ := (C.mem_star ..).mp ((C.mem_linePoints ..).mp q.property)
  obtain ⟨t,ht⟩ := C.incident q j
  rw [hj] at ht
  exact ⟨t,ht⟩

omit [Fintype L] in
private def line_parameter (l : L) : C.linePoints l ↪ K where
  toFun q := (point_parameter l q).choose
  inj' := by
    intro u v h
    apply Subtype.ext
    apply C.distinct
    dsimp only at h
    rw [(point_parameter l u).choose_spec,(point_parameter l v).choose_spec,h]

omit [Fintype L] in
theorem line_derivative_of_count (l : L) {f : Poly (Fin d) K} {n k : ℕ}
    (degree : f.totalDegree≤n) (jets : ∀q,Vanishes k (C.point q) f) (i : Exponent d)
    (many : n+((C.linePoints l).card-1)*i.degree<(C.linePoints l).card*k) :
    lineRestriction (C.base l) (C.direction l) (hasse i f)=0 := by
  let e := line_parameter (C:=C) l
  refine line_derivative_zero _ _ (univ.map e) (fun _ => k) degree ?_ i ?_
  · intro t ht
    obtain ⟨q,_,rfl⟩ := mem_map.mp ht
    change Vanishes k (linePoint _ _ (point_parameter l q).choose) f
    rw [←(point_parameter l q).choose_spec]
    exact jets _
  · simpa using many

/-- The coefficient in the second inequality in Lemma 4.5. -/
def lineSlope (d : ℕ) (M ε : ℝ) := ((d:ℝ)-1)/M - d*(M-d+1)/(M*(M-d))*ε

theorem count_of_order_lt {M ε : ℝ} (tight : Tight C M) (hd : 0<d)
    (nontrivial : (d:ℝ)<M) (l : L) {m n k : ℕ} (hk : ((1-ε)*d/M)*n≤k)
    (hm : (m:ℝ)<lineSlope d M ε*n) :
    n+((C.linePoints l).card-1)*m<(C.linePoints l).card*k := by
  have cp := tight.line_size hd l
  have pos : 0<M := (Nat.cast_pos.mpr hd).trans nontrivial
  have den : 0<M-d := sub_pos.mpr nontrivial
  have size : 1≤(C.linePoints l).card := by
    exact_mod_cast (show (1:ℝ)≤(C.linePoints l).card by linarith)
  have scale : (M-d)*(lineSlope d M ε*n)=(M-d+1)*(((1-ε)*d/M)*n)-n := by
    dsimp [lineSlope]; field_simp; ring
  have left := mul_lt_mul_of_pos_left hm den
  rw [scale] at left
  have right := mul_le_mul_of_nonneg_left hk (by linarith : 0≤M-d+1)
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub size,Nat.cast_one,Nat.cast_mul,cp]
  linarith

omit [Fintype L] in
private theorem recorded_mono (n : ℕ) (w : P→ℝ) (o : P→ℕ) (p : P)
    {t u : ℕ} (h : t≤u) : recordedTests C n w o p t⊆recordedTests C n w o p u := by
  intro a ha
  obtain ⟨ad,s,hs,st,lines⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ad,s,hs,st.trans_le h,lines⟩

omit [Fintype L] in
theorem Separates.point_order {n : ℕ} {o : P→ℕ} {p : P} {t k : ℕ} {f : Poly (Fin d) K}
    (h : Separates (C:=C) n o p t f) (stop : t≤(n+1)*Fintype.card P)
    (ct : ∀q,visits n (fun _ => 1) o t q=k) (q : P) : Vanishes k (C.point q) f := by
  rw [←ct q]
  apply vanishes_recorded (fun _ => one_pos) o t h.2.1 _ q
  intro x a ha
  exact h.2.2 x a (recorded_mono n _ o x (by split <;> first | rfl | assumption) ha)

omit [Fintype L] in
theorem Separates.new_jet {n : ℕ} {o : P→ℕ} {p : P} {t : ℕ} {f : Poly (Fin d) K}
    (h : Separates (C:=C) n o p t f) :
    ∃a∈recordedTests C n (fun _ => 1) o p ((n+1)*Fintype.card P) \
      recordedTests C n (fun _ => 1) o p t,C.jet p a f≠0 := by
  by_contra! none
  have vanish := vanishes_recorded (C:=C) (n:=n) (w:=fun _ => 1) (fun _ => one_pos) o
    ((n+1)*Fintype.card P) h.2.1 (fun q a ha => ?_) p
  · rw [visits_full,C.vanishes_iff_jets] at vanish
    have nz : pull (C.chart p) f≠0 := fun eq =>
      h.1 ((pull (C.chart p)).injective (eq.trans (map_zero _).symm))
    obtain ⟨a,ha⟩ := support_nonempty.mpr nz
    exact (mem_support_iff.mp ha) (vanish a (Nat.lt_succ_of_le
      ((le_totalDegree ha).trans ((degree_pull ..).trans h.2.1))))
  · by_cases e : q=p
    · subst q
      by_cases ht : a∈recordedTests C n (fun _ => 1) o p t
      · exact h.2.2 p a (by simpa using ht)
      · exact none a (mem_sdiff.mpr ⟨ha,ht⟩)
    · exact h.2.2 q a (by simpa only [if_neg e] using ha)

/-- Lemma 4.5 on the nonsingleton branch M>d. All derivatives of order below
the displayed line bound restrict to zero as formal polynomials on the line. -/
theorem lemma4_5 {M ε : ℝ} (tight : Tight C M) (hd : 0<d) (nontrivial : (d:ℝ)<M)
    {n t : ℕ} {p : P} {o : P→ℕ} {f : Poly (Fin d) K} (h : Separates (C:=C) n o p t f)
    (stop : t≤(n+1)*Fintype.card P) (ct : ∀q,visits n (fun _ => 1) o t q=⌈((1-ε)*d/M)*n⌉₊) :
    (∀q,Vanishes ⌈((1-ε)*d/M)*n⌉₊ (C.point q) f) ∧
    (∀l i,(i.degree:ℝ)<lineSlope d M ε*n → lineRestriction (C.base l) (C.direction l) (hasse i f)=0) ∧
    ∃a∈recordedTests C n (fun _ => 1) o p ((n+1)*Fintype.card P) \
      recordedTests C n (fun _ => 1) o p t,C.jet p a f≠0 := by
  have jets := h.point_order stop ct
  refine ⟨jets,fun l i hi => line_derivative_of_count l h.2.1 jets i ?_,h.new_jet⟩
  exact count_of_order_lt tight hd nontrivial l (Nat.le_ceil _) hi

end
end TightJoints.Structural
