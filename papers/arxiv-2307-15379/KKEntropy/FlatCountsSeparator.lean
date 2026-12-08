import KKEntropy.FlatCountsJets

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial Module Finset
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] [DecidableEq P] {k n : ℕ}

def layer (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) :
    residual x v n →ₗ[K] (↥(boundedExponents k (v p))→K) :=
  LinearMap.pi fun a => (((aeval (x p)).toLinearMap.comp (hasse a.val)).comp
    (restrictSupport K (boundedExponents k n : Set (Exponent k))).subtype).comp (residual x v n).subtype

omit [DecidableEq P] in
theorem layer_at (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ)
    (f : residual x v n) (a : boundedExponents k (v p)) :
    layer x v p n f a=eval (x p) (hasse a.val f.val.val) := by simp [layer]

set_option backward.isDefEq.respectTransparency false in
theorem layer_rank (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) :
    finrank K (layer x v p n).range=increment x n v p := by
  letI : Module.Finite K (Space K k n) := Module.Finite.of_basis
    (basisRestrictSupport K (boundedExponents k n : Set (Exponent k)))
  have le := antitone x n (advance_ge v p)
  have ker : (layer x v p n).ker=(residual x (advance v p) n).comap (residual x v n).subtype := by
    ext f
    rw [LinearMap.mem_ker,Submodule.mem_comap]
    change (layer x v p n f=0) ↔ ∀ q, Vanishes (advance v p q) (x q) f.val.val
    constructor
    · intro eq q a ha
      by_cases hq : q=p
      · subst q
        have idx : a∈boundedExponents k (v p) := mem_boundedExponents.mpr (by simpa [advance] using ha)
        simpa [layer_at] using congrFun eq ⟨a,idx⟩
      · exact f.property q a (by simpa [advance,hq] using ha)
    · intro h
      funext a
      rw [layer_at]
      exact h p a.val (by simpa [advance] using mem_boundedExponents.mp a.property)
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥(residual x v n))
    (V₂:=↥(boundedExponents k (v p))→K) (layer x v p n)
  rw [ker,(Submodule.comapSubtypeEquivOfLe le).finrank_eq] at h
  unfold increment
  exact Nat.eq_sub_of_add_eq h

/-- A coordinate separating p and q supplies the linear factor. The factor
may vanish at other points without affecting the comparison at p. -/
private theorem topJet_linear_mul (x : Fin k→K) (i : Fin k) (c : K)
    (f : Poly (Fin k) K) {r : ℕ} (van : Vanishes r x f) (a : Exponent k) (ha : a.degree≤r) :
    eval x (hasse a ((X i-C c)*f))=(x i-c)*eval x (hasse a f) := by
  classical
  rw [eval_hasse,eval_hasse,map_mul,map_sub]
  rw [show shift x (X i)=C (x i)+X i by simp [shift],show shift x (C c)=C c by simp [shift,algebraMap_eq]]
  rw [sub_mul,add_mul,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul']
  have low : (if i∈a.support then coeff (a-Finsupp.single i 1) (shift x f) else 0)=0 := by
    split
    next h =>
      have hi : Finsupp.single i 1≤a := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
      have degree : (a-Finsupp.single i 1).degree+1=a.degree := by
        simpa only [map_add,Finsupp.degree_single] using congrArg Finsupp.degree (tsub_add_cancel_of_le hi)
      rw [←eval_hasse]
      exact van _ (by omega)
    next => rfl
  rw [low]
  ring

/-- The separator comparison between consecutive degree bounds for the
flat-joint rank increments, as in Tidor–Yu–Zhao Lemma 3.3. -/
theorem separator (x : P→Fin k→K) (inj : Function.Injective x) (n : ℕ) (v : P→ℕ)
    {p q : P} (diff : p≠q) : increment x n v p ≤ increment x (n+1) (advance v q) p := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,x p i≠x q i := by
    by_contra! same
    exact diff (inj (funext same))
  let c := x p i-x q i
  have cn : c≠0 := sub_ne_zero.mpr hi
  let t := advance v q
  have tp : t p=v p := by simp [t,advance,diff]
  have embed (f : residual x v n) :
      ∃ g : residual x t (n+1), ∀ a, a.degree≤v p →
        eval (x p) (hasse a g.val.val)=eval (x p) (hasse a f.val.val) := by
    let h : Poly (Fin k) K := (X i-C (x q i))*f.val.val
    have deg : h.totalDegree≤n+1 := (totalDegree_mul ..).trans (by
      have low : (X i-C (x q i)).totalDegree≤1 := (totalDegree_sub ..).trans (by simp)
      have := Nat.add_le_add low (degree f.val)
      omega)
    have hv : ∀ j,Vanishes (t j) (x j) h := by
      intro j a ha
      have hr : a.degree≤v j := by by_cases eq : j=q <;> simp_all [t,advance]; omega
      rw [show h=(X i-C (x q i))*f.val.val from rfl,topJet_linear_mul _ _ _ _ (f.property j) a hr]
      by_cases eq : j=q
      · simp [eq]
      · rw [f.property j a (by simpa [t,advance,eq] using ha),mul_zero]
    let g : Space K k (n+1) := ⟨c⁻¹ • h,by
      intro a ha
      apply mem_boundedExponents.mpr
      have ord : (c⁻¹ • h).totalDegree≤n+1 :=
        (by rw [smul_eq_C_mul]; exact (totalDegree_mul ..).trans (by simpa using deg))
      exact (le_totalDegree ha).trans ord⟩
    have hg : g∈residual x t (n+1) := by
      intro j a ha
      change eval (x j) (hasse a (c⁻¹ • h))=0
      rw [map_smul,smul_eq_C_mul,map_mul,hv j a ha,mul_zero]
    refine ⟨⟨g,hg⟩,fun a ha => ?_⟩
    change eval (x p) (hasse a (c⁻¹ • h))=_
    rw [map_smul,smul_eq_C_mul,map_mul,eval_C,show h=(X i-C (x q i))*f.val.val from rfl,
      topJet_linear_mul _ _ _ _ (f.property p) a ha]
    change c⁻¹*(c*_) = _
    rw [inv_mul_cancel_left₀ cn]
  rw [←layer_rank,←layer_rank]
  let e : (boundedExponents k (t p) : Type _) ≃ (boundedExponents k (v p) : Type _) :=
    Equiv.setCongr (by rw [tp])
  let φ := LinearEquiv.piCongrLeft' K (fun _ : boundedExponents k (v p) => K) e.symm
  have contains : (layer x v p n).range.map φ.toLinearMap≤(layer x t p (n+1)).range := by
    rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
    obtain ⟨g,hg⟩ := embed f
    refine ⟨g,?_⟩
    funext a
    rw [layer_at]
    change _ = layer x v p n f (e a)
    rw [layer_at]
    have h := hg a.val (tp ▸ mem_boundedExponents.mp a.property)
    exact h
  simpa only [LinearEquiv.finrank_map_eq] using Submodule.finrank_mono contains

end
end KKEntropy.Questions.FlatCounts.Jets
