import TightJoints.Curves.Stages
import KKEntropy.Joints.Dimension

namespace TightJoints.Lines
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d n : ℕ}
    (C : Configuration K P L d) (T : Curves.Timestamp P n)

/-- The exponents retained at a joint before a specified stopping time. -/
def timedTests (t : ℕ) (p : P) : Finset (Exponent d) :=
  (boundedExponents d n).filter fun a => ∃ k : Fin (n+1), k.val = a.degree ∧
    (T.time (p,k)).val < t ∧ ∀ i, (∑ q ∈ C.linePoints (C.pick p i), T.count q (T.time (p,k)).val) ≤
      n + ((C.linePoints (C.pick p i)).card-1)*(a.degree-a i)

private theorem vanishes_at_cut (t : ℕ) {f : Poly (Fin d) K} (degree : f.totalDegree ≤ n)
    (conditions : ∀ p, ∀ a ∈ timedTests C T t p, C.jet p a f = 0) :
    ∀ p, Vanishes (T.count p t) (C.point p) f := by
  have good (s : ℕ) : ∀ p (k : Fin (n+1)), (T.time (p,k)).val = s → s < t →
      ∀ a : Exponent d, a.degree = k.val → C.jet p a f = 0 := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro p k stamp earlier a size
      have known (q : P) : Vanishes (T.count q s) (C.point q) f := by
        apply (C.vanishes_iff_jets ..).mpr
        intro b low
        have limit := T.count_le q s
        let j : Fin (n+1) := ⟨b.degree, by omega⟩
        have before := (T.prior_iff q j s).mp low
        exact ih _ before q j rfl (before.trans earlier) b rfl
      by_cases lines : ∀ i, (∑ q ∈ C.linePoints (C.pick p i), T.count q s) ≤
          n + ((C.linePoints (C.pick p i)).card-1)*(a.degree-a i)
      · apply conditions p a
        exact mem_filter.mpr ⟨mem_boundedExponents.mpr (by omega), k, size.symm,
          stamp ▸ earlier, stamp ▸ lines⟩
      · push Not at lines
        obtain ⟨i,hi⟩ := lines
        exact C.jet_zero_of_line p a i _ degree known hi
  intro p
  apply (C.vanishes_iff_jets ..).mpr
  intro a low
  have := T.count_le p t
  let k : Fin (n+1) := ⟨a.degree,by omega⟩
  exact good _ p k rfl ((T.prior_iff p k t).mp low) a rfl

private theorem point_on_line (l : L) (q : C.linePoints l) :
    ∃ t : K, C.point q = linePoint (C.base l) (C.direction l) t := by
  obtain ⟨i,hi⟩ := (C.mem_star ..).mp ((C.mem_linePoints ..).mp q.property)
  obtain ⟨t,ht⟩ := C.incident q i
  rw [hi] at ht
  exact ⟨t,ht⟩

/-- Lemma 3.5, for an arbitrary priority timestamp. The line conclusion
uses the multiplication form of Lemma 3.3, which includes one-point lines. -/
theorem lemma3_5 (t : ℕ) {f : Poly (Fin d) K} (degree : f.totalDegree ≤ n)
    (conditions : ∀ p, ∀ a ∈ timedTests C T t p, C.jet p a f = 0) :
    (∀ p, Vanishes (T.count p t) (C.point p) f) ∧
      ∀ l (i : Exponent d), n + ((C.linePoints l).card-1)*i.degree < ∑ q ∈ C.linePoints l, T.count q t →
        lineRestriction (C.base l) (C.direction l) (hasse i f) = 0 := by
  have known := vanishes_at_cut C T t degree conditions
  refine ⟨known, fun l i many => ?_⟩
  let e : C.linePoints l ↪ K := ⟨fun q => (point_on_line C l q).choose, by
    intro q u eq
    apply Subtype.ext
    apply C.distinct
    change (point_on_line C l q).choose = (point_on_line C l u).choose at eq
    rw [(point_on_line C l q).choose_spec,(point_on_line C l u).choose_spec,eq]⟩
  let r := Function.extend e (fun q => T.count q.val t) (fun _ => 0)
  have value (q) : r (e q) = T.count q.val t := e.injective.extend_apply _ _ q
  apply line_derivative_zero _ _ (univ.map e) r degree _ i
  · simp only [card_map,card_univ,Fintype.card_coe,sum_map,value]
    rw [(C.linePoints l).sum_coe_sort (fun q => T.count q t)]
    exact many
  · intro u hu
    obtain ⟨q,_,rfl⟩ := mem_map.mp hu
    rw [value]
    change Vanishes _ (linePoint _ _ (point_on_line C l q).choose) f
    rw [← (point_on_line C l q).choose_spec]
    exact known _

/-- Corollary 3.6 counts all recorded tests at the final time. -/
theorem corollary3_6 [Nonempty P] :
    (n+d).choose d ≤ ∑ p, (timedTests C T (Fintype.card (Event P n)) p).card := by
  let t := Fintype.card (Event P n)
  let S := boundedExponents d n
  let V := restrictSupport K (S : Set (Exponent d))
  let values : V →ₗ[K] (p : P) → ↥(timedTests C T t p) → K :=
    LinearMap.pi fun p => LinearMap.pi fun a => (C.jet p a.val).comp V.subtype
  have inj : Function.Injective values := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f zero
    apply Subtype.ext
    change f.val = 0
    have degree : f.val.totalDegree ≤ n := Finset.sup_le fun a ha =>
      mem_boundedExponents.mp (f.property ha)
    let p := Classical.arbitrary P
    have van := vanishes_at_cut C T t degree (fun q a ha => congrFun (congrFun zero q) ⟨a,ha⟩) p
    rw [show T.count p t = n+1 from T.count_all p] at van
    apply (pull (C.chart p)).injective
    rw [map_zero]
    apply MvPolynomial.ext
    intro a
    rw [coeff_zero]
    by_contra nz
    have low : a.degree ≤ n := (le_totalDegree (mem_support_iff.mpr nz)).trans
      ((degree_pull (C.chart p) f.val).trans degree)
    exact nz ((C.vanishes_iff_jets ..).mp van a (Nat.lt_succ_of_le low))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have dim : Module.finrank K V = S.card :=
    (Module.finrank_eq_card_basis (basisRestrictSupport K (S : Set (Exponent d)))).trans
      ((Fintype.card_congr (Equiv.refl ↥S)).trans (Fintype.card_coe _))
  rw [dim,Module.finrank_pi_fintype] at bound
  simpa only [S,card_boundedExponents,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using bound

end
end TightJoints.Lines
