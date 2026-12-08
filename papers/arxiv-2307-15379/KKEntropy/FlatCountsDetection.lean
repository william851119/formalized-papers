import KKEntropy.FlatCountsSlices
import KKEntropy.FlatCountsSites
import Mathlib.Data.Prod.Lex

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] [Fintype P] {k m n : ℕ}

/-- At the earliest nonzero Taylor coefficient, in order of adjusted degree
and then of point label, all earlier coefficients vanish at every joint. -/
theorem earliest [Nonempty P] (x : P → Fin k → K) (tag : P → ℕ) (a : P → ℤ)
    (f : Poly (Fin k) K) (bound : f.totalDegree≤n) (nz : f≠0) :
    ∃ p r, r≤n ∧ (¬Vanishes (r+1) (x p) f) ∧ ∀ q,Vanishes (before tag a p r q) (x q) f := by
  classical
  let bad := (univ ×ˢ boundedExponents k n).filter
    (fun z : P × Exponent k => eval (x z.1) (hasse z.2 f) ≠ 0)
  have mem (p : P) (b : Exponent k) : (p,b)∈bad ↔ b.degree≤n ∧ eval (x p) (hasse b f)≠0 := by
    simp [bad]
  have limited (p : P) (b : Exponent k) (h : eval (x p) (hasse b f)≠0) : b.degree≤n := by
    by_contra! above
    exact h (by rw [hasse_eq_zero_of_totalDegree_lt _ _ (bound.trans_lt above),map_zero])
  have live : bad.Nonempty := by
    let p := Classical.arbitrary P
    have dn : shift (x p) f≠0 := fun h => nz ((shift (x p)).injective (h.trans (map_zero _).symm))
    obtain ⟨b,hb⟩ := support_nonempty.mpr dn
    have nz' : eval (x p) (hasse b f)≠0 := by rwa [eval_hasse,←mem_support_iff]
    exact ⟨(p,b),(mem p b).mpr ⟨limited p b nz',nz'⟩⟩
  let time (z : P × Exponent k) := toLex ((z.2.degree:ℤ)-a z.1,tag z.1)
  obtain ⟨⟨p,b⟩,hb,minimal⟩ := exists_min_image bad time live
  obtain ⟨small,detected⟩ := (mem p b).mp hb
  refine ⟨p,b.degree,small,fun h => detected (h b (by omega)),?_⟩
  intro q c early
  by_contra hn
  apply (not_lt_of_ge (minimal (q,c) ((mem q c).mpr ⟨limited q c hn,hn⟩)))
  apply Prod.Lex.toLex_lt_toLex.mpr
  change (c.degree:ℤ)-a q < b.degree-a p ∨ (c.degree:ℤ)-a q = b.degree-a p ∧ tag q<tag p
  unfold before at early
  split at early <;> omega

omit [Fintype P] in
/-- Replacement in one flat direction block. The transverse coefficients stay
fixed, while a selected coefficient of the same longitudinal degree detects
the polynomial. The proof uses the same flat coordinates at all its sites. -/
theorem replace_on_flat (x : P → Fin k → K) (tag : P → ℕ) (a : P → ℤ)
    (p : P) (h : Fin m → ℕ) (b : Exponent k) (f : Poly (Fin (k+m)) K)
    (bound : f.totalDegree≤n)
    (earlier : ∀ q,Vanishes (before tag a p (exponent h b).degree q) (coordinates 0 (x q)) f)
    (detected : eval (coordinates 0 (x p)) (hasse (exponent h b) f) ≠ 0) :
    ∃ c ∈ kept x (before tag a p b.degree) p n,
      c.degree=b.degree ∧ eval (coordinates 0 (x p)) (hasse (exponent h c) f) ≠ 0 := by
  classical
  let s : Space K k n := ⟨slice h f, fun j hj => mem_boundedExponents.mpr
    ((le_totalDegree hj).trans ((slice_degree h f).trans bound))⟩
  have orders (q : P) : Vanishes (before tag a p b.degree q) (x q) s.val := by
    intro c low
    change eval (x q) (hasse c (slice h f))=0
    rw [eval_hasse_slice]
    apply earlier q
    rw [exponent_degree,exponent_degree]
    unfold before at low ⊢
    split_ifs at low ⊢ <;> omega
  by_contra! missing
  have zero (c) (hc : c∈kept x (before tag a p b.degree) p n) : eval (x p) (hasse c s.val)=0 := by
    change eval (x p) (hasse c (slice h f))=0
    rw [eval_hasse_slice]
    exact missing c hc ((kept_degree _ _ _ _ hc).trans (before_self ..))
  have vanish := kept_detect x _ p n s orders zero
  rw [before_self] at vanish
  exact detected ((eval_hasse_slice h b (x p) f).symm.trans (vanish b (by omega)))

def selected (x : P → Fin k → K) (tag : P → ℕ) (a : P → ℤ) (p : P) (n : ℕ) :
    Finset (Exponent k) := (range (n+1)).biUnion fun r => kept x (before tag a p r) p n

omit [Fintype P] in
theorem card_selected_le (x : P → Fin k → K) (tag : P → ℕ) (a : P → ℤ) (p : P) (n : ℕ) :
    (selected x tag a p n).card ≤ assigned x tag a n p := by
  unfold selected assigned
  exact card_biUnion_le.trans (sum_le_sum fun r _ => (card_kept x _ p n).le)

end
end KKEntropy.Questions.FlatCounts.Jets
