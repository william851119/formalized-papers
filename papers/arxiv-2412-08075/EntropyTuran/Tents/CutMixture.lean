import EntropyTuran.Tents.CutUpper

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {c N i : ℕ} {G : Finset (Finset V)}

theorem petal_face (T : Finset (Fin N)) (t0 : ∃m∈T,m.val=0) (tc : T.card=i+1) (m : Fin N) :
    (cutForest (c:=c) T t0 tc).face (petal c m) := by
  refine Or.inr ⟨wing m,insert_subset ((wing_in_wing ..).mpr (Or.inl rfl)) ?_⟩
  apply cut_subset (fun _ _ => core_in_wing ..)
  exact fun _ h => False.elim (wing_not_roots _ h)

theorem roots_face (T : Finset (Fin N)) (t0 : ∃m∈T,m.val=0) (tc : T.card=i+1) :
    (cutForest (c:=c) T t0 tc).face (roots c N) := by
  let m := t0.choose
  exact (cutForest T t0 tc).downward (subset_insert _ _) (petal_face T t0 tc m)

def cutEntropy (P : Law (Ordered G (c+i+1))) (T : Finset (Fin N)) :=
  faceEntropy P c + ∑ m : Fin N, increment P (c+(T.filter (m < ·)).card+1)

/-- Equation (7.1), before grouping equal factors into runs. -/
theorem cut_entropy (P : Law (Ordered G (c+i+1))) (T : Finset (Fin N)) :
    (∑ v : CutVertex c N,increment P (cutBag T v).card) = cutEntropy P T := by
  let e : (Fin c ⊕ Fin N) ≃ CutVertex c N := Equiv.refl _
  rw [←e.sum_comp]
  rw [Fintype.sum_sum_type]
  change (∑ v : Fin c, increment P (cutBag T (core v : CutVertex c N)).card) +
    (∑ m : Fin N, increment P (cutBag T (wing m : CutVertex c N)).card) = _
  simp only [cutBag_card_core,cutBag_card_wing,cutEntropy]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun t => increment P (t+1)) c]
  simp only [increment,Nat.add_sub_cancel,sum_range_sub,faceEntropy_zero,sub_zero]

/-- Finite-cut mixture estimate used in Lemma 7.4 and Theorem 8.1.
The multiplicity counts the actual partial-forest homomorphisms. -/
theorem cut_mixture {I : Type*} [Fintype I] [Nonempty I] (P : Law (Ordered G (c+i+1)))
    (symm : Spectral.Symmetric P) (T : I → Finset (Fin N))
    (starts : ∀ j, ∃m∈T j,m.val=0) (counts : ∀ j,(T j).card=i+1) {a : ℕ} (ha : 0 < a)
    (cap : ∀ z : CutVertex c N → V, (univ.filter (fun j =>
      PartialHom (cutForest (T j) (starts j) (counts j)).face G z)).card ≤ a) :
    (∑ j, exp (cutEntropy P (T j))) ≤
      a * exp (faceEntropy P c + (N : ℝ) * increment P (c+1)) := by
  choose Q hom edge ents using fun j => sample_all P symm (cutForest (T j) (starts j) (counts j))
  have bound : overlapAtMost a Q := by
    intro z
    apply le_trans (card_le_card ?_) (cap z)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,hom j z (mem_filter.mp hj).2⟩
  obtain ⟨w,_,low⟩ := lemma3_9 ha Q bound
  have faces (E : Finset (CutVertex c N)) (h : ∀ j, (cutForest (T j) (starts j) (counts j)).face E) :
      nats (push (mixture w Q) (fun z (v : E) => z v)) = faceEntropy P E.card := by
    let j : I := Classical.arbitrary _
    have le := (cutForest (T j) (starts j) (counts j)).size (h j)
    rw [common_marginal _ _ _ (faceLaw P E le) (fun p => edge p E (h p)), nats_faceLaw P symm]
  have base := faces (roots c N) (fun j => roots_face _ (starts j) (counts j))
  rw [roots_card] at base
  have upper := cut_upper P (mixture w Q) base (fun m =>
    (faces (petal c m) (fun j => petal_face _ (starts j) (counts j) m)).trans
      (congrArg (faceEntropy P) (petal_card c m)))
  have value (j) : nats (Q j) = cutEntropy P (T j) := (ents j).trans (cut_entropy P (T j))
  simp only [value] at low
  exact low.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr upper) (Nat.cast_nonneg _))

omit [Fintype V] in
theorem cut_disjoint_cap {I : Type*} [Fintype I] (uni : Uniform G (c+i+1))
    (free : TwoTentFree G (c+i+1)) (T : I → Finset (Fin N)) (inj : Function.Injective T)
    (starts : ∀ j, ∃m∈T j,m.val=0) (counts : ∀ j,(T j).card=i+1) (z : CutVertex c N → V) :
    (univ.filter (fun j => PartialHom (cutForest (T j) (starts j) (counts j)).face G z)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ne
  exact cut_separation uni free _ _ (starts a) (starts b) (counts a) (counts b)
    (fun eq => ne (inj eq)) z (mem_filter.mp ha).2 (mem_filter.mp hb).2

end
end EntropyTuran.Tents
