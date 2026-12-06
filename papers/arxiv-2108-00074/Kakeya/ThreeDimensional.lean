import Kakeya.Leading
import Kakeya.Dehomogenize
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The simple three-dimensional argument in §2. Coordinate zero is the
unrestricted exponent of the paper's third variable. -/

namespace Kakeya
open MvPolynomial
noncomputable section
universe u
variable {F : Type u} [Field F] [Fintype F]

private theorem grid_zero {n : ℕ} (f : Poly (Fin n) F) (h : ∀ b, eval b f=0)
    (bounded : f ∈ restrictDegree (Fin n) F (Fintype.card F-1)) : f=0 := by
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
  apply (renameEquiv F e).injective
  rw [map_zero,renameEquiv_apply]
  apply MvPolynomial.eq_zero_of_eval_eq_zero _ F
  · intro b; rw [eval_rename]; exact h _
  · apply (mem_restrictDegree_iff_sup ..).mpr
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← degreeOf_def,degreeOf_rename_of_injective e.injective,degreeOf_def]
    exact (mem_restrictDegree_iff_sup ..).mp bounded i

def simpleSupport (q : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {m | m.degree < 2*q ∧ ∀ i : Fin 2, m i.succ < q}

/-- Lemma 3. Double zeros on an almost Kakeya set force the polynomial to vanish. -/
theorem simple_polynomial_eq_zero (K : Set (Fin 3 → F)) (hK : IsAlmostKakeya K)
    (f : Poly (Fin 3) F) (support : (f.support:Set _) ⊆ simpleSupport (Fintype.card F))
    (double : ∀ p ∈ K, Vanishes 2 p f) : f=0 := by
  classical
  let q := Fintype.card F
  by_contra fn
  let D := f.totalDegree
  let G := homogeneousComponent D f
  have fdeg : D < 2*q := by
    obtain ⟨m,hm,eq⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr fn) (fun m ↦ m.degree)
    have eq' : D = m.degree := eq
    rw [eq']
    exact (support hm).1
  have zero (b : Fin 2 → F) : eval b (specializeAt 1 G) = 0 := by
    obtain ⟨a,all⟩ := hK b
    let v : Fin 3 → F := Fin.cons 1 b
    have d := (natDegree_lineRestriction_le a v f).trans_lt fdeg
    have vanish := eq_zero_of_line_roots (lineRestriction a v f) 2 (by decide) (by simpa [q,Nat.mul_comm] using d)
      (fun t ↦ line_jet_dvd a v t 2 (double _ (all t)))
    rw [eval_specializeAt,← lineRestriction_top a v f D le_rfl,vanish,Polynomial.coeff_zero]
  have nz := specializeAt_one_ne_zero (homogeneousComponent_isHomogeneous D f) (top_component_ne_zero fn)
  apply nz
  apply grid_zero _ zero
  apply (mem_restrictDegree ..).mpr
  intro m hm i
  obtain ⟨j,hj⟩ := support_specializeAt_one G hm
  have cf := mem_support_iff.mp hj
  rw [show G=homogeneousComponent D f from rfl,coeff_homogeneousComponent] at cf
  split at cf
  · have bound := (support (mem_support_iff.mpr cf)).2 i
    simpa only [Finsupp.cons_succ] using (by omega : m.cons j i.succ ≤ Fintype.card F - 1)
  · contradiction

private def simpleTuples (q : ℕ) := (a : Fin q) × (b : Fin q) × Fin (2*q-a.val-b.val)

private def simpleTupleEquiv (q : ℕ) : simpleSupport q ≃ simpleTuples q where
  toFun m := ⟨⟨m.val 1,m.property.2 0⟩, ⟨m.val 2,m.property.2 1⟩,
    ⟨m.val 0,by
      have h := m.property.1
      simp only [Finsupp.degree_eq_sum,Fin.sum_univ_succ,Finset.univ_eq_empty,
        Finset.sum_empty,Nat.add_zero,Fin.succ_zero_eq_one] at h
      change m.val 0 + (m.val 1 + m.val 2) < 2*q at h
      change m.val 0 < 2*q-m.val 1-m.val 2
      omega⟩⟩
  invFun u := ⟨Finsupp.equivFunOnFinite.symm (Fin.cons u.2.2.val (Fin.cons u.1.val (Fin.cons u.2.1.val Fin.elim0))),by
    constructor
    · have h := u.2.2.isLt
      simp only [Finsupp.degree_eq_sum,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
      change u.2.2.val + (u.1.val+u.2.1.val) < 2*q
      omega
    · intro i
      fin_cases i
      · exact u.1.isLt
      · exact u.2.1.isLt⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv u := by cases u with | mk a v => cases v; rfl

theorem simpleSupport_card (q : ℕ) : Nat.card (simpleSupport q) = q^3+q^2 := by
  classical
  rw [Nat.card_congr (simpleTupleEquiv q)]
  change Nat.card ((a : Fin q) × (b : Fin q) × Fin (2*q-a.val-b.val)) = _
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sigma,Fintype.card_fin]
  have summand (a b : Fin q) : 2*q-a.val-b.val = (q-a.val)+(q-b.val) := by have := a.isLt; have := b.isLt; omega
  simp_rw [summand,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum]
  have duplicate : (∑ a : Fin q, (q-a.val)) + (∑ a : Fin q, (q-a.val)) = q*(q+1) := by
    conv_lhs => lhs; rw [← Equiv.sum_comp (Fin.revPerm (n:=q)) (fun a ↦ q-a.val)]
    rw [← Finset.sum_add_distrib]
    have one (a : Fin q) : q-(Fin.revPerm a).val + (q-a.val) = q+1 := by
      change q-(q-(a.val+1))+(q-a.val)=q+1
      have := a.isLt
      omega
    calc
      _ = ∑ _ : Fin q, (q+1) := Finset.sum_congr rfl (fun x _ ↦ one x)
      _ = _ := by simp
  nlinarith

def simpleSpace (F : Type*) [Field F] (q : ℕ) : Submodule F (Poly (Fin 3) F) :=
  Finsupp.supported F F (simpleSupport q)

omit [Fintype F] in
theorem simpleSpace_finrank (q : ℕ) : Module.finrank F (simpleSpace F q) = q^3+q^2 := by
  classical
  letI : Finite (simpleTuples q) := by unfold simpleTuples; infer_instance
  letI : Finite (simpleSupport q) := Finite.of_equiv _ (simpleTupleEquiv q).symm
  letI := Fintype.ofFinite (simpleSupport q)
  change Module.finrank F (Finsupp.supported F F (simpleSupport q)) = _
  rw [(Finsupp.supportedEquivFinsupp (M:=F) (R:=F) (simpleSupport q)).finrank_eq,Module.finrank_finsupp_self]
  simpa only [Nat.card_eq_fintype_card] using simpleSupport_card q

def jetExponent (j : Option (Fin 3)) : Fin 3 →₀ ℕ := j.elim 0 fun i ↦ Finsupp.single i 1

def simpleJet (p : Fin 3 → F) : simpleSpace F (Fintype.card F) →ₗ[F] (Option (Fin 3) → F) :=
  LinearMap.pi fun j ↦ (aeval (R:=F) p).toLinearMap.comp
    ((hasse (jetExponent j)).comp (simpleSpace F (Fintype.card F)).subtype)

theorem simpleJet_eq_zero_iff (p : Fin 3 → F) (f : simpleSpace F (Fintype.card F)) :
    simpleJet p f = 0 ↔ Vanishes 2 p f.val := by
  constructor
  · intro h m hm
    rcases (show m.degree = 0 ∨ m.degree = 1 by omega) with zero|one
    · have eq := (Finsupp.degree_eq_zero_iff m).mp zero
      subst m
      exact congrFun h none
    · have mem : m ∈ Set.range (fun j : Fin 3 ↦ Finsupp.single j 1) := by
        rw [Finsupp.range_single_one]; exact one
      obtain ⟨i,rfl⟩ := mem
      exact congrFun h (some i)
  · intro h
    funext j
    cases j with
    | none => exact h 0 (by simp)
    | some i => exact h (Finsupp.single i 1) (by simp)

/-- Theorem 2. Four scalar conditions at each point bound the dimension of
the source space, giving the exact lower bound even for almost Kakeya sets. -/
theorem three_dimensional_bound (K : Set (Fin 3 → F)) (hK : IsAlmostKakeya K) :
    Fintype.card F^3+Fintype.card F^2 ≤ 4*K.ncard := by
  classical
  let φ := LinearMap.pi (fun p : K ↦ simpleJet p.val)
  have inj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hz
    apply Subtype.ext
    apply simple_polynomial_eq_zero K hK f.val f.property
    intro p hp
    exact (simpleJet_eq_zero_iff p f).mp (congrFun hz ⟨p,hp⟩)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [simpleSpace_finrank,Module.finrank_pi_fintype] at dim
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_option,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at dim
  change _ ≤ 4*Nat.card K
  rw [Nat.card_eq_fintype_card,Nat.mul_comm 4]
  exact dim

end
end Kakeya
