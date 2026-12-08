import KKEntropy.Independence
import HypergraphJoints.Conditional
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace HypergraphJoints
open Finset Real CliquePowers.Entropy KKEntropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {V W : I → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

theorem independent_push_first {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : Law A) (q : Law C) (f : A → B) :
    independent (push μ f) q = push (independent μ q) (fun z => (f z.1,z.2)) := by
  apply Law.ext_mass
  rintro ⟨b,c⟩
  rw [push_mass,Fintype.sum_prod_type]
  change (push μ f).mass b * q.mass c = _
  rw [push_mass,sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases eq : f a=b
  · simp [eq,independent]
  · simp [eq]

private theorem rectangle (D : ∀ i, Law (V i)) (s : ∀ i, V i → Prop) :
    (∑ x, if ∀ i, s i (x i) then (independentLaw D).mass x else 0) =
      ∏ i, ∑ x, if s i x then (D i).mass x else 0 := by
  rw [Fintype.prod_sum]
  simp [Fintype.prod_ite_zero, independentLaw]

theorem independent_eval (D : ∀ i, Law (V i)) (i : I) :
    push (independentLaw D) (fun x => x i) = D i := by
  apply Law.ext_mass
  intro y
  let s (j : I) (v : V j) := ∀ h : j=i, h ▸ v = y
  have event (x : ∀ i, V i) : (∀ j, s j (x j)) ↔ x i=y :=
    ⟨fun h => h i rfl, fun h j eq => by subst j; exact h⟩
  have factors (j : I) : (∑ v, if s j v then (D j).mass v else 0) =
      if j=i then (D i).mass y else 1 := by
    by_cases eq : j=i
    · subst j; simp [s]
    · simp [s,eq,(D j).total]
  rw [push_mass]
  refine Eq.trans ?_ ((rectangle D s).trans ?_)
  · apply sum_congr rfl
    intro x _
    by_cases hy : x i = y
    · rw [if_pos hy,if_pos ((event x).mpr hy)]
    · rw [if_neg hy,if_neg (fun h => hy ((event x).mp h))]
  · trans ∏ j, if j=i then (D i).mass y else 1
    · apply prod_congr rfl
      intro j _
      convert! factors j using 2
      split <;> simp_all
    · simp

theorem independent_map (D : ∀ i, Law (V i)) (f : ∀ i, V i → W i) :
    push (independentLaw D) (fun x i => f i (x i)) =
      independentLaw (fun i => push (D i) (f i)) := by
  apply Law.ext_mass
  intro y
  simp only [push_mass, funext_iff, independentLaw]
  exact rectangle D (fun i v => f i v = y i)

theorem independent_entropy (D : ∀ i, Law (V i)) :
    nats (independentLaw D) = ∑ i, nats (D i) := by
  have pushed : push (independentLaw D) id = independentLaw D := by
    apply Law.ext_mass; intro x
    rw [push_mass]
    change (∑ z, if z=x then (independentLaw D).mass z else 0) = _
    rw [Finset.sum_ite_eq',if_pos (mem_univ x)]
  have h := (proposition2_3 (independentLaw D) id).2
  simp only [id_eq, independent_eval, pushed] at h
  exact h.mpr (fun x => rfl)

/-- Tensor powers remove a fixed additive error from an entropy inequality. -/
theorem remove_additive_constant {A B c : ℝ} (h : ∀ n : ℕ, (n : ℝ)*A ≤ n*B+c) : A ≤ B := by
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (c / (A-B))
  have strict := (div_lt_iff₀ (sub_pos.mpr lt)).mp hn
  linarith [h n]

/-- Tensor powers remove a fixed factor from a counting inequality. -/
theorem remove_product_constant {A B c : ℝ} (bp : 0 ≤ B)
    (h : ∀ n : ℕ, A^n ≤ c*B^n) : A ≤ B := by
  rcases bp.eq_or_lt with eq|pos
  · simpa [←eq] using h 1
  by_contra! lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c ((one_lt_div pos).mpr lt)
  rw [div_pow] at hn
  exact (not_lt_of_ge (h n)) ((lt_div_iff₀ (pow_pos pos _)).mp hn)

end
end HypergraphJoints
