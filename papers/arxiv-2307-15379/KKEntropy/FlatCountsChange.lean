import KKEntropy.FlatCountsDetection
import KKEntropy.FlatCountsBlocks

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial
open scoped Classical
noncomputable section
variable {K A B : Type*} [Field K]

theorem shift_shift (x y : A → K) (f : Poly A K) :
    shift x (shift y f)=shift (x+y) f := by
  have eq : (shift x).toAlgHom.comp (shift y).toAlgHom = (shift (x+y)).toAlgHom := by
    ext j
    simp [shift,Pi.add_apply,add_comm,add_left_comm]
  exact DFunLike.congr_fun eq f

theorem shift_zero (f : Poly A K) : shift (0 : A → K) f=f := by
  have eq : (shift (0 : A → K)).toAlgHom = AlgHom.id K _ := by
    ext j
    simp [shift]
  exact DFunLike.congr_fun eq f

theorem shift_rename (e : A ≃ B) (x : A → K) (f : Poly A K) :
    shift (x ∘ e.symm) (rename e f) = rename e (shift x f) := by
  have eq : (shift (x ∘ e.symm)).toAlgHom.comp (rename e) =
      (rename e).comp (shift x).toAlgHom := by
    ext j
    simp [shift]
  exact DFunLike.congr_fun eq f

theorem jet_rename (e : A ≃ B) (x : A → K) (b : A →₀ ℕ) (f : Poly A K) :
    eval (x ∘ e.symm) (hasse (Finsupp.equivMapDomain e b) (rename e f)) = eval x (hasse b f) := by
  rw [eval_hasse,eval_hasse,shift_rename,Finsupp.equivMapDomain_eq_mapDomain,
    coeff_rename_mapDomain _ e.injective]

theorem reindex_degree [Fintype A] [Fintype B] (e : A ≃ B) (b : A →₀ ℕ) :
    (Finsupp.equivMapDomain e b).degree=b.degree := by
  simp only [Finsupp.degree_eq_sum,Finsupp.equivMapDomain_apply]
  exact e.symm.sum_comp b

theorem vanishes_rename [Fintype A] [Fintype B] (e : A ≃ B) (x : A → K) (f : Poly A K) (m : ℕ) :
    Vanishes m (x ∘ e.symm) (rename e f) ↔ Vanishes m x f := by
  constructor
  · intro h b hb
    rw [←jet_rename e]
    exact h _ (by rwa [reindex_degree])
  · intro h c hc
    let b := Finsupp.equivMapDomain e.symm c
    have eq : Finsupp.equivMapDomain e b=c := by ext j; simp [b]
    rw [←eq,jet_rename]
    exact h b ((reindex_degree e.symm c).trans_lt hc)

variable {P : Type*} {k m n : ℕ}

/-- Translate the polynomial on the flat by its fixed coordinate for the
base joint. The ambient coordinates are now centered at that joint. -/
theorem replace_centered (x : P → Fin k → K) (tag : P → ℕ) (a : P → ℤ)
    (p : P) (h : Fin m → ℕ) (b : Exponent k) (f : Poly (Fin (k+m)) K)
    (bound : f.totalDegree≤n)
    (earlier : ∀ q,Vanishes (before tag a p (exponent h b).degree q) (coordinates 0 (x q-x p)) f)
    (detected : coeff (exponent h b) f≠0) :
    ∃ c ∈ kept x (before tag a p b.degree) p n,
      c.degree=b.degree ∧ coeff (exponent h c) f≠0 := by
  classical
  let g := shift (-x p) (slice h f)
  have degree : g.totalDegree≤n := by
    have hdeg : (shift (-x p) (slice h f)).totalDegree ≤ (slice h f).totalDegree := by
      apply Finset.sup_le
      intro c hc
      by_contra! exceed
      exact mem_support_iff.mp hc (by
        rw [←eval_hasse,hasse_eq_zero_of_totalDegree_lt _ _ exceed,map_zero])
    exact hdeg.trans ((slice_degree h f).trans bound)
  let s : Space K k n := ⟨g,fun _ hj => mem_boundedExponents.mpr ((le_totalDegree hj).trans degree)⟩
  have value (q : P) (c : Exponent k) : eval (x q) (hasse c g) =
      eval (coordinates 0 (x q-x p)) (hasse (exponent h c) f) := by
    rw [←eval_hasse_slice,eval_hasse,eval_hasse,sub_eq_add_neg]
    exact congrArg (coeff c) (shift_shift _ _ _)
  have center (c : Exponent k) : eval (x p) (hasse c g)=coeff (exponent h c) f := by
    rw [eval_hasse,show g=shift (-x p) (slice h f) from rfl,shift_shift,add_neg_cancel,
      shift_zero,slice_coeff]
  have orders (q : P) : Vanishes (before tag a p b.degree q) (x q) s.val := by
    intro c low
    rw [show s.val=g from rfl,value]
    apply earlier q
    rw [exponent_degree,exponent_degree]
    unfold before at low ⊢
    split_ifs at low ⊢ <;> omega
  by_contra! none
  have vanish := kept_detect x _ p n s orders (fun c hc =>
    (center c).trans (none c hc ((kept_degree _ _ _ _ hc).trans (before_self ..))))
  rw [before_self] at vanish
  exact detected ((center b).symm.trans (vanish b (by omega)))

end
end KKEntropy.Questions.FlatCounts.Jets
