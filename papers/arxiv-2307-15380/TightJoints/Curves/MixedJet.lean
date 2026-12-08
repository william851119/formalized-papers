import TightJoints.Curves.DirectionalJet
import TightJoints.Curves.Differential
import Mathlib.Data.List.FinRange

namespace TightJoints.Curves

open Module Finset MvPolynomial
noncomputable section
variable {d : ℕ} {K : Type*} [Field K] {C : Curve d K} {p v : Point d K} {a : ℕ}

def Curve.DirectionalJet.operator (D : C.DirectionalJet p v a) : Module.End K (Ambient d K) :=
  ∑ b ∈ Kakeya.boundedExponents d a, D.weight b • Kakeya.hasse b

theorem Curve.DirectionalJet.order (D : C.DirectionalJet p v a) : D.operator ∈ operators d K a :=
  (operators d K a).sum_mem (fun _ hb => (operators d K a).smul_mem _
    (hasse_mem (Kakeya.mem_boundedExponents.mp hb)))

theorem Curve.DirectionalJet.zero_at (D : C.DirectionalJet p v a) (f : Ambient d K) (hf : f ∈ C.ideal) :
    eval p (D.operator f) = 0 := by
  simpa only [Curve.DirectionalJet.operator, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    smul_eval] using D.localZero f hf

theorem hasse_zero_end : (Kakeya.hasse 0 : Module.End K (Ambient d K)) = 1 := by
  apply LinearMap.ext
  intro f
  change Kakeya.hasse 0 f = f
  rw [f.as_sum, map_sum]
  apply sum_congr rfl
  intro b _
  simp [Kakeya.hasse_monomial_index]

theorem product_order {ι : Type*} (D : ι → Module.End K (Ambient d K)) (r : ι → ℕ)
    (order : ∀ i, D i ∈ operators d K (r i)) (I : List ι) :
    (I.map D).prod ∈ operators d K (I.map r).sum := by
  induction I with
  | nil => simpa only [List.map_nil, List.prod_nil, List.sum_nil, ← hasse_zero_end] using
      (hasse_mem (d := d) (K := K) (a := 0) (n := 0) (by simp))
  | cons i I ih => simpa only [List.map_cons, List.prod_cons, List.sum_cons] using operators_mul (order i) ih

/-- Definition 2.10: compose the chosen pure-direction operators in the
coordinate order. -/
def mixedOperator {C : Fin d → Curve d K} {v : Fin d → Point d K} (a : Fin d →₀ ℕ)
    (D : ∀ i, (C i).DirectionalJet p (v i) (a i)) : Module.End K (Ambient d K) :=
  ((List.finRange d).map (fun i => (D i).operator)).prod

/-- Proposition 2.13, using only the pointwise vanishing property of the
chosen pure-direction jets. -/
theorem proposition2_13 {C : Fin d → Curve d K} {v : Fin d → Point d K} (a : Fin d →₀ ℕ)
    (D : ∀ i, (C i).DirectionalJet p (v i) (a i)) (i : Fin d) {m : ℕ}
    (small : a.degree - a i < m) (f : Ambient d K) (vanishes : (C i).VanishesAlong m f) :
    eval p (mixedOperator a D f) = 0 := by
  let op (j : Fin d) := (D j).operator
  have ord (j : Fin d) := (D j).order
  obtain ⟨before, after, split⟩ := List.append_of_mem (List.mem_finRange i)
  have total : ((List.finRange d).map (fun j => a j)).sum = a.degree := by
    rw [← List.ofFn_eq_map, Fin.sum_ofFn, Finsupp.degree_eq_sum]
  rw [split, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at total
  let E := (before.map op).prod
  let F := (after.map op).prod
  have e := product_order op (fun j => a j) ord before
  have h := product_order op (fun j => a j) ord after
  have comm : Commute E (op i) := operators_commute e (ord i)
  have reorder : mixedOperator a D = op i * (E * F) := by
    change ((List.finRange d).map op).prod = _
    rw [split, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    exact comm.left_comm F
  rw [reorder]
  apply (D i).zero_at
  apply (C i).operator_vanishes (operators_mul e h) _ vanishes
  omega

end
end TightJoints.Curves
