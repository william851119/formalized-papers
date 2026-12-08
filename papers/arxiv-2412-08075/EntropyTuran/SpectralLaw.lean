import CliquePowers.Ordered
import CliquePowers.EntropyBits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.StdSimplex

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)} {k : ℕ}
abbrev Edge (A : Finset (Finset V)) (k : ℕ) := Ordered A k

/-- Definition 5.1. An arbitrary edge law with uniform order conditional on the edge. -/
def Symmetric (P : Law (Edge A k)) : Prop :=
  ∀ e : Equiv.Perm (Fin k), push P (Ordered.reindex e) = P

def marginal (i : Fin k) (P : Law (Edge A k)) : Law V :=
  push P (fun s => Ordered.tuple s i)

theorem marginal_eq {P : Law (Edge A k)} (symm : Symmetric P) (i j : Fin k) :
    marginal i P = marginal j P := by
  let e := Equiv.swap i j
  have h := congrArg (fun Q => marginal i Q) (symm e)
  change push (push P (Ordered.reindex e)) _ = _ at h
  rw [push_comp] at h
  simpa only [Function.comp_def,Ordered.reindex_tuple,e,Equiv.swap_apply_left,marginal] using h.symm

def monomial (x : V → ℝ) (s : Edge A k) : ℝ := ∏ j, x (Ordered.tuple s j)
def polynomial (A : Finset (Finset V)) (k : ℕ) (x : V → ℝ) : ℝ :=
  ∑ s : Edge A k, monomial x s

omit [Fintype V] [DecidableEq V] in
theorem monomial_nonneg (x : V→ℝ) (nn : ∀ v,0≤x v) (s : Edge A k) : 0≤monomial x s :=
  prod_nonneg (fun _ _ => nn _)

omit [Fintype V] [DecidableEq V] in
theorem monomial_reindex (x : V→ℝ) (e : Equiv.Perm (Fin k)) (s : Edge A k) :
    monomial x (Ordered.reindex e s) = monomial x s :=
  Equiv.prod_comp e (fun j => x (Ordered.tuple s j))

def productLaw (x : V→ℝ) (nn : ∀ v,0≤x v) (pos : 0<polynomial A k x) : Law (Edge A k) where
  mass s := monomial x s / polynomial A k x
  nonneg s := div_nonneg (monomial_nonneg x nn s) pos.le
  total := by simp only [div_eq_mul_inv,←sum_mul]; exact mul_inv_cancel₀ pos.ne'

omit [Fintype V] in
theorem productLaw_symmetric (x : V→ℝ) (nn : ∀ v,0≤x v) (pos : 0<polynomial A k x) :
    Symmetric (productLaw x nn pos) := by
  intro e
  apply Law.ext_mass
  intro s
  rw [push_mass]
  simp only [Equiv.apply_eq_iff_eq_symm_apply,productLaw,sum_ite_eq',mem_univ,if_true]
  apply congrArg (· / _)
  simpa using (monomial_reindex x e ((Ordered.reindex e).symm s)).symm

/-- The exponent defining the entropic p-density, in nats. -/
def logScore (p : ℝ) (i : Fin k) (P : Law (Edge A k)) : ℝ :=
  nats P - (k:ℝ)/p * nats (marginal i P)

theorem uniform_order_sum {P : Law (Edge A k)} (symm : Symmetric P) (i : Fin k) (g : V→ℝ) :
    (∑ s, P.mass s * ∑ j,g (Ordered.tuple s j)) =
      (k:ℝ) * ∑ v,(marginal i P).mass v * g v := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have h (j : Fin k) : (∑ s,P.mass s*g (Ordered.tuple s j)) = ∑ v,(marginal i P).mass v*g v := by
    rw [←marginal_eq symm j i]; exact (push_expect P _ g).symm
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_sum ..

theorem marginal_pos {P : Law (Edge A k)} (symm : Symmetric P) (i : Fin k) (s : Edge A k)
    (hs : 0<P.mass s) (j : Fin k) : 0<(marginal i P).mass (Ordered.tuple s j) := by
  rw [marginal_eq symm i j]
  exact push_mass_pos_of P _ hs

omit [Fintype V] [DecidableEq V] in
theorem product_pos_coord {x : V→ℝ} (nn : ∀v,0≤x v) {s : Edge A k}
    (h : 0<monomial x s) (j : Fin k) : 0<x (Ordered.tuple s j) := by
  apply lt_of_le_of_ne (nn _) (Ne.symm _)
  intro z
  exact h.ne' (prod_eq_zero (mem_univ j) z)

theorem productLaw_marginal_support (x : V→ℝ) (nn : ∀v,0≤x v) (z : 0<polynomial A k x) (i : Fin k)
    (v : V) (hv : 0<(marginal i (productLaw x nn z)).mass v) : 0<x v := by
  obtain ⟨s,rfl,hs⟩ := (push_mass_pos_iff (productLaw x nn z) _ v).mp hv
  exact product_pos_coord nn ((div_pos_iff_of_pos_right z).mp hs) i

theorem product_entropy (x : V→ℝ) (nn : ∀ v,0≤x v) (z : 0<polynomial A k x) (i : Fin k) :
    nats (productLaw x nn z) = log (polynomial A k x) -
      (k:ℝ) * ∑ v,(marginal i (productLaw x nn z)).mass v * log (x v) := by
  let P := productLaw x nn z
  change nats P=_
  have row (s : Edge A k) : term (P.mass s) =
      P.mass s * log (polynomial A k x) - P.mass s * ∑ j,log (x (Ordered.tuple s j)) := by
    rcases (P.nonneg s).eq_or_lt with zero|hs
    · simp [←zero,term]
    · have pos : 0<monomial x s := (div_pos_iff_of_pos_right z).mp hs
      change -(P.mass s * log (monomial x s / polynomial A k x)) = _
      rw [log_div pos.ne' z.ne', monomial,log_prod (fun j _ => (product_pos_coord nn pos j).ne')]
      ring
  rw [nats]; simp_rw [row]
  rw [sum_sub_distrib,←sum_mul,P.total,one_mul]
  exact congrArg (log (polynomial A k x) - ·) (uniform_order_sum (productLaw_symmetric x nn z) i (fun v => log (x v)))

end
end EntropyTuran.Spectral
