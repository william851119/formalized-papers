import TightJoints.Curves.PrincipalSymbol

namespace TightJoints.Curves

open Finset Module MvPolynomial KKEntropy.Joints
noncomputable section
variable {d : ℕ} {K : Type*} [Field K]

private def expSum (a : Fin d →₀ ℕ) (I : List (Fin d)) :=
  (I.map (fun i => Finsupp.single i (a i))).sum

private theorem expSum_zero (a : Fin d →₀ ℕ) (I : List (Fin d)) (j : Fin d) (miss : j ∉ I) :
    expSum a I j = 0 := by
  induction I with
  | nil => simp [expSum]
  | cons i I ih =>
    have ne : j ≠ i := fun eq => miss (List.mem_cons.mpr (Or.inl eq))
    have rest := ih (fun mem => miss (List.mem_cons_of_mem _ mem))
    change (Finsupp.single i (a i) + expSum a I) j = 0
    simp [rest, Finsupp.single_eq_of_ne ne]

private theorem pure_product (a : Fin d →₀ ℕ) (I : List (Fin d)) (unique : I.Nodup) :
    (I.map (fun i => (Kakeya.hasse (Finsupp.single i (a i)) : Module.End K (Ambient d K)))).prod =
      Kakeya.hasse (expSum a I) := by
  induction I with
  | nil => simpa [expSum] using (hasse_zero_end (d := d) (K := K)).symm
  | cons i I ih =>
    rw [List.map_cons, List.prod_cons, ih unique.of_cons]
    apply LinearMap.ext
    intro f
    change Kakeya.hasse (Finsupp.single i (a i)) (Kakeya.hasse (expSum a I) f) =
      Kakeya.hasse (Finsupp.single i (a i) + expSum a I) f
    rw [hasse_comp]
    have eq (j : Fin d) : (((Finsupp.single i (a i) j + expSum a I j).choose (expSum a I j) : ℕ) : K) = 1 := by
      by_cases same : j = i
      · subst j; simp [expSum_zero a I i (List.nodup_cons.mp unique).1]
      · simp [Finsupp.single_eq_of_ne same]
    simp [eq]

theorem axis_product {C : Fin d → Curve d K} {p : Point d K} (a : Fin d →₀ ℕ)
    (D : ∀ i, (C i).DirectionalJet p (axis i) (a i)) :
    mixedOperator a D - Kakeya.hasse a ∈ lower d K a.degree := by
  have prod := pure_product (K := K) a (List.finRange d) (List.nodup_finRange d)
  have sum_eq : expSum a (List.finRange d) = a := by
    rw [expSum, ← List.ofFn_eq_map, Fin.sum_ofFn]
    ext j
    simp
  rw [sum_eq] at prod
  have h := product_lower (fun i => (D i).operator) (fun i => Kakeya.hasse (Finsupp.single i (a i)))
    (fun i => a i) (fun i => (D i).order) (fun i => hasse_mem (by simp))
    (fun i => (D i).lower_axis) (List.finRange d)
  rw [prod, ← List.ofFn_eq_map, Fin.sum_ofFn, ← Finsupp.degree_eq_sum] at h
  exact h

/-- For a polynomial whose lower jet vanishes, the mixed curve derivative
equals the coefficient of the matching monomial in centered coordinates. -/
theorem axis_mixed_eq_coeff {C : Fin d → Curve d K} (a : Fin d →₀ ℕ)
    (D : ∀ i, (C i).DirectionalJet 0 (axis i) (a i)) (g : Ambient d K)
    (vanishes : Kakeya.Vanishes a.degree 0 g) :
    eval 0 (mixedOperator a D g) = coeff a g := by
  have h := eval_lower_zero (axis_product a D) vanishes
  have shift : (Kakeya.shift (0 : Point d K)).toAlgHom = AlgHom.id K _ := by
    ext1 i; simp [Kakeya.shift]
  have eq : Kakeya.shift 0 g = g := DFunLike.congr_fun shift g
  simpa only [LinearMap.sub_apply, map_sub, sub_eq_zero, Kakeya.eval_hasse, eq] using h

end
end TightJoints.Curves
