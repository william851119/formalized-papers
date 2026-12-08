import TightJoints.Varieties.Functionals
import TightJoints.Varieties.Clock

namespace TightJoints.Varieties
open Curves Module MvPolynomial Finset
open KKEntropy.Questions.FlatCounts.Jets (before before_self)
noncomputable section
variable {K P : Type*} [Field K] {d : ℕ}

theorem operator_degree {m n : ℕ} {O : End K (Ambient d K)} (ord : O∈operators d K m)
    (f : Ambient d K) (hf : f.totalDegree≤n) : (O f).totalDegree≤n := by
  apply (mem_restrictTotalDegree ..).mp
  induction ord using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b,_,rfl⟩ := hu
    apply (mem_restrictTotalDegree ..).mpr
    exact (Kakeya.hasse_totalDegree_le b f).trans ((Nat.sub_le ..).trans hf)
  | zero => simp
  | add x y _ _ hx hy => exact (restrictTotalDegree ..).add_mem hx hy
  | smul c x _ hx => exact (restrictTotalDegree ..).smul_mem _ hx

theorem operator_vanishes {m t : ℕ} {O : End K (Ambient d K)} (ord : O∈operators d K m)
    (p : Point d K) (f : Ambient d K) (hf : Kakeya.Vanishes t p f) : Kakeya.Vanishes (t-m) p (O f) := by
  rw [Kakeya.vanishes_iff_mem]
  let I := (RingHom.ker (eval p))^(t-m)
  change O f∈I
  induction ord using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b,le,rfl⟩ := hu
    apply (Kakeya.vanishes_iff_mem ..).mp
    intro c small
    rw [hasse_comp,smul_eval,hf (c+b) (by rw [map_add]; omega),mul_zero]
  | zero => exact I.zero_mem
  | add x y _ _ hx hy => exact I.add_mem hx hy
  | smul c x _ hx => exact (I.restrictScalars K).smul_mem c hx

namespace Sites
variable [Fintype P] [DecidableEq P] {V : Variety K d} (X : Sites V P)

abbrev Index (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) :=
  Σ r : Fin (X.cutoff n+1), Fin (X.increment n (before tag a p r) p)

theorem card_index (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) :
    Fintype.card (X.Index tag a n p)=X.assigned tag a n p := by
  simp only [Index,Fintype.card_sigma,Fintype.card_fin,assigned]
  exact Fin.sum_univ_eq_sum_range (fun r => X.increment n (before tag a p r) p) _

def selected (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (j : X.Index tag a n p) :
    End K (Ambient d K) :=
  (X.select_layer (before tag a p j.1) p n).choose j.2

theorem selected_order (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (j : X.Index tag a n p) :
    X.selected tag a n p j∈operators d K j.1.val := by
  have h : X.selected tag a n p j∈operators d K (before tag a p j.1 p) :=
    (X.select_layer (before tag a p j.1) p n).choose_spec.1 j.2
  rwa [before_self] at h

/-- Replace one local functional in a detecting product without changing
its order. All the other operators together have order at most m. -/
theorem replace (tag : P→ℕ) (a : P→ℤ) {n r m : ℕ} (p : P)
    (f : Ambient d K) (degree : f.totalDegree≤n)
    (prior : ∀q,Kakeya.Vanishes (before tag a p (r+m) q) (X.point q) f)
    {R O : End K (Ambient d K)} (remainder : R∈operators d K m)
    (localZero : ∀g,V.restrict g∈X.ideal p^(r+1) → eval (X.point p) (O g)=0)
    (live : eval (X.point p) (O (R f))≠0) :
    ∃ j : X.Index tag a n p, j.1.val=r ∧ eval (X.point p) ((X.selected tag a n p j) (R f))≠0 := by
  classical
  let v := before tag a p r
  have self : v p=r := before_self tag a p r
  have hf : V.restrict (R f)∈V.space n := V.mem_filtered (operator_degree remainder f degree)
  have hv : (⟨V.restrict (R f),hf⟩ : V.space n)∈X.residual v n := by
    intro q
    apply V.restrict_mem_power
    intro c lo
    apply operator_vanishes remainder (X.point q) f (prior q) c
    unfold v before at lo
    unfold before
    split_ifs at lo ⊢ <;> omega
  have nz : V.restrict (R f)∉X.ideal p^(r+1) := fun h => live (localZero _ h)
  have bound : r<X.cutoff n+1 := by
    by_contra! large
    have hi : X.cutoff n<v p := by omega
    rw [X.exhausted n _ hi] at hv
    have eq : V.restrict (R f)=0 := congrArg Subtype.val ((Submodule.mem_bot _).mp hv)
    exact nz (eq ▸ (X.ideal p^(r+1)).zero_mem)
  have find : ∃ j : Fin (X.increment n v p),eval (X.point p) ((X.select_layer v p n).choose j (R f))≠0 := by
    by_contra! missing
    apply nz
    simpa only [self] using (X.select_layer v p n).choose_spec.2 (R f) hf hv missing
  obtain ⟨j,good⟩ := find
  exact ⟨⟨⟨r,bound⟩,j⟩,rfl,good⟩

end Sites
end
end TightJoints.Varieties
