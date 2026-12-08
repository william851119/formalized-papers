import TightJoints.Varieties.Ranks

namespace TightJoints.Varieties.Sites
open Module MvPolynomial Curves Finset LinearMap
open KKEntropy.Questions.FlatCounts.Jets (advance advance_ge)
open scoped Classical
noncomputable section
variable {d : ℕ} {K P : Type*} [Field K] [DecidableEq P] {V : Variety K d} (X : Sites V P)

/-- The new jet layer restricted to functions satisfying the earlier orders. -/
def quotientJet (v : P → ℕ) (p : P) (n r : ℕ) :
    X.residual v n →ₗ[K] V.Ring ⧸ (X.ideal p ^ (r + 1)) :=
  ((Ideal.Quotient.mkₐ K _).toLinearMap.comp (V.space n).subtype).comp (X.residual v n).subtype

abbrev layer (v : P → ℕ) (p : P) (n : ℕ) := X.quotientJet v p n (v p)

private theorem kernel_image (v : P → ℕ) (p : P) (n : ℕ) :
    (ker (X.layer v p n)).map (X.residual v n).subtype = X.residual (advance v p) n := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩ q
    by_cases eq : q=p
    · subst q
      change g.val.val ∈ X.ideal p ^ (advance v p p)
      rw [advance,Function.update_self]
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((LinearMap.mem_ker).mp hg)
    · simpa [advance,eq] using g.property q
  · intro hf
    let g : X.residual v n := ⟨f,X.antitone n (advance_ge v p) hf⟩
    refine ⟨g,LinearMap.mem_ker.mpr ?_,rfl⟩
    change Ideal.Quotient.mk _ f.val = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [advance] using hf p

theorem layer_rank (v : P → ℕ) (p : P) (n : ℕ) : finrank K (range (X.layer v p n)) = X.increment n v p := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(X.residual v n))
    (V₂ := V.Ring ⧸ X.ideal p ^ (v p+1)) (X.layer v p n)
  have eq := (Submodule.equivMapOfInjective (X.residual v n).subtype Subtype.val_injective
    (ker (X.layer v p n))).finrank_eq
  rw [X.kernel_image] at eq
  unfold increment
  omega

/-- Multiplying by a normalized affine separator keeps the leading jet at
p and raises the vanishing order at q. This is [21], Lemma 5.3. -/
theorem separator (n : ℕ) (v : P → ℕ) {p q : P} (diff : p≠q) :
    X.increment n v p ≤ X.increment (n+1) (advance v q) p := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,X.point p i≠X.point q i := by
    by_contra! eq; exact diff (X.distinct (funext eq))
  let c := X.point p i-X.point q i
  have nz : c≠0 := sub_ne_zero.mpr hi
  let h : Ambient d K := MvPolynomial.C c⁻¹*(MvPolynomial.X i-MvPolynomial.C (X.point q i))
  let g := V.restrict h
  have deg : g ∈ V.space 1 := by
    apply V.mem_filtered
    apply (totalDegree_mul ..).trans
    simpa using (totalDegree_sub (MvPolynomial.X i : Ambient d K) (MvPolynomial.C (X.point q i)))
  have gp : g-1 ∈ X.ideal p := by
    change V.evalAt _ _ (g-1)=0
    rw [map_sub,map_one, show V.evalAt _ _ g=eval (X.point p) h from rfl]
    simp [h,c, sub_ne_zero.mpr hi]
  have gq : g ∈ X.ideal q := by change eval _ h=0; simp [h]
  have same : advance v q p=v p := by simp [advance,diff]
  let π := Ideal.Quotient.mkₐ K (X.ideal p ^ (v p+1))
  let L := (π.toLinearMap.comp (V.space (n+1)).subtype).comp (X.residual (advance v q) (n+1)).subtype
  have rg : range (X.layer v p n) ≤ range L := by
    rintro _ ⟨f,rfl⟩
    let f' : V.space (n+1) := ⟨g*f.val.val, Nat.add_comm 1 n ▸ V.filtered_mul deg f.val.property⟩
    have ok : f'∈X.residual (advance v q) (n+1) := by
      intro j
      by_cases eq : j=q
      · subst j
        change g*f.val.val ∈ X.ideal q ^ (advance v q q)
        rw [advance,Function.update_self,Submodule.pow_succ, mul_comm g]
        exact Ideal.mul_mem_mul (f.property q) gq
      · change g*f.val.val ∈ X.ideal j ^ (advance v q j)
        rw [advance,Function.update_of_ne eq]
        exact Ideal.mul_mem_left _ g (f.property j)
    refine ⟨⟨f',ok⟩,Ideal.Quotient.eq.mpr ?_⟩
    change g*f.val.val-f.val.val∈X.ideal p^(v p+1)
    rw [←sub_one_mul,Submodule.pow_succ,mul_comm (g-1)]
    exact Ideal.mul_mem_mul (f.property p) gp
  rw [←X.layer_rank,←X.layer_rank]
  have eq : finrank K (range (X.layer (advance v q) p (n+1))) = finrank K (range L) := by
    change finrank K (range (X.quotientJet (advance v q) p (n+1) (advance v q p))) =
      finrank K (range (X.quotientJet (advance v q) p (n+1) (v p)))
    rw [same]
  rw [eq]
  exact Submodule.finrank_mono rg

end
end TightJoints.Varieties.Sites
