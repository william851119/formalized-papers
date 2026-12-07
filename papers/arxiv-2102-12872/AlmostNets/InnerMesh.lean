import AlmostNets.RadixDegree
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp

namespace AlmostNets
open Finset
open scoped BigOperators

private theorem chooseDepth {q : ℕ} (hq : 1 < (q : ℝ)) (h : ℕ) {w : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ k : ℕ, (q : ℝ)^h ≤ (q : ℝ)^k * w ∧ (q : ℝ)^k * w ≤ (q : ℝ)^(h+1) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q : ℝ)^h / w) hq
  have existsDepth : ∃ j : ℕ, (q : ℝ)^h ≤ (q : ℝ)^j * w :=
    ⟨k, ((div_lt_iff₀ hw).mp hk).le⟩
  refine ⟨Nat.find existsDepth, Nat.find_spec existsDepth, ?_⟩
  generalize he : Nat.find existsDepth = j
  cases j with
  | zero => simpa using hw'.trans (one_le_pow₀ hq.le)
  | succ j =>
    have prev := Nat.find_min existsDepth (show j < Nat.find existsDepth by omega)
    rw [pow_succ, pow_succ]
    calc (q : ℝ)^j * q * w = ((q : ℝ)^j * w) * q := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge prev) (by positivity)

private theorem innerCells {Q : ℕ} (hQ : 0 < Q) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ A : Finset (Fin Q),
      (∀ t ∈ A, Set.Ico ((t : ℝ)/Q) (((t : ℝ)+1)/Q) ⊆ Set.Ioo a b) ∧
      (Q : ℝ) * (b-a)-2 ≤ A.card := by
  let lo := ⌊a*Q⌋₊ + 1
  let hi := ⌊b*Q⌋₊
  have pQ : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have top : hi ≤ Q := Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hb pQ.le)
  let I := Finset.Ico lo hi
  let e : ↥I ↪ Fin Q :=
    ⟨fun t => ⟨t.val, (Finset.mem_Ico.mp t.property).2.trans_le top⟩,
      fun _ _ eq => Subtype.ext (congrArg Fin.val eq)⟩
  refine ⟨I.attach.map e, ?_, ?_⟩
  · intro t ht x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨jl, ju⟩ := Finset.mem_Ico.mp j.property
    have lower : a*Q < (lo : ℝ) := by simpa [lo] using Nat.lt_floor_add_one (a*Q)
    have upper : (hi : ℝ) ≤ b*Q := Nat.floor_le (mul_nonneg (ha.trans hab.le) pQ.le)
    have jlo : (lo : ℝ) ≤ j.val := by exact_mod_cast jl
    have jup : (j.val : ℝ)+1 ≤ hi := by exact_mod_cast ju
    change (j.val : ℝ)/Q ≤ x ∧ x < ((j.val : ℝ)+1)/Q at hx
    exact ⟨(lt_div_iff₀ pQ).mpr (lower.trans_le jlo) |>.trans_le hx.1,
      hx.2.trans_le ((div_le_iff₀ pQ).mpr (jup.trans upper))⟩
  · simp only [card_map, card_attach, I, Nat.card_Ico]
    have al : (lo : ℝ) ≤ a*Q+1 := by
      simpa [lo] using add_le_add_right (Nat.floor_le (mul_nonneg ha pQ.le)) 1
    have bu : b*Q < (hi : ℝ)+1 := Nat.lt_floor_add_one _
    by_cases order : lo ≤ hi
    · rw [Nat.cast_sub order]
      linarith
    · have ordR : (hi : ℝ) ≤ lo := by exact_mod_cast le_of_not_ge order
      have nonneg := Nat.cast_nonneg (α := ℝ) (hi-lo)
      linarith

/-- An open rectangle admits an inner grid of almost its full volume. The additional
total digit depth is uniform over the level and the shape of the rectangle. -/
theorem inner_mesh_at {q d : ℕ} (hq : 2≤q) (hd : 0<d) {η : ℝ} (ηpos : 0<η) (ηsmall : η<1)
    (h : ℕ) (hh : 2*(d:ℝ)/η < (q:ℝ)^h) :
    ∀ (n : ℕ) (a b : Fin d → ℝ),
      (∀ i, 0≤a i ∧ a i<b i ∧ b i≤1) → (∏ i, (b i-a i))=((q:ℝ)^n)⁻¹ →
      ∃ (k : Fin d → ℕ) (A : ∀ i, Finset (Fin (q^(k i)))),
        (∑ i, k i)≤n+(h+1)*d ∧
        (∀ i t, t∈A i → Set.Ico ((t:ℝ)/(q:ℝ)^k i) (((t:ℝ)+1)/(q:ℝ)^k i) ⊆ Set.Ioo (a i) (b i)) ∧
        (1-η)*(q:ℝ)^(∑ i, k i) ≤ (q:ℝ)^n * ∏ i, ((A i).card:ℝ) := by
  classical
  have qb : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have d1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  intro n a b box vol
  choose k low high using fun i => chooseDepth qb h (sub_pos.mpr (box i).2.1)
    (by linarith [(box i).1, (box i).2.2] : b i-a i ≤ 1)
  choose A inside count using fun i => innerCells (pow_pos (show 0<q by omega) (k i))
    (box i).1 (box i).2.1 (box i).2.2
  let v i := (q:ℝ)^k i * (b i-a i)
  have vp i : 0 ≤ v i := mul_nonneg (by positivity) (sub_nonneg.mpr (box i).2.1.le)
  have product : (∏ i, v i) * (q:ℝ)^n = (q:ℝ)^(∑ i, k i) := by
    simp only [v, prod_mul_distrib, prod_pow_eq_pow_sum, vol]
    field_simp
  have upper : ∏ i, v i ≤ ((q : ℝ)^(h+1))^d := by
    simpa using Finset.prod_le_prod (s := univ) (fun i _ => vp i) (fun i _ => high i)
  have budget : (∑ i, k i) ≤ n+(h+1)*d := by
    apply (pow_le_pow_iff_right₀ qb).mp
    rw [pow_add, pow_mul, mul_comm, ←product]
    exact mul_le_mul_of_nonneg_right upper (by positivity)
  have fraction : η/(d:ℝ) ≤ 1 := (div_le_iff₀ dp).mpr (by linarith)
  have loss i : 2 ≤ (η/(d:ℝ))*v i := by
    have big := (div_lt_iff₀ ηpos).mp (hh.trans_le (low i))
    rw [div_mul_eq_mul_div, le_div_iff₀ dp]
    linarith
  have coord i : (1-η/(d:ℝ))*v i ≤ ((A i).card:ℝ) := by
    have cnt := count i
    push_cast at cnt
    change v i - 2 ≤ _ at cnt
    linarith [loss i]
  have counts := Finset.prod_le_prod (s:=univ)
    (fun i _ => mul_nonneg (sub_nonneg.mpr fraction) (vp i)) (fun i _ => coord i)
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at counts
  have bp := one_add_mul_le_pow (a := -(η/(d:ℝ))) (by linarith : -2 ≤ -(η/(d:ℝ))) d
  have de : (d:ℝ)*(η/(d:ℝ))=η := by field_simp
  rw [mul_neg, de] at bp
  simp only [←sub_eq_add_neg] at bp
  refine ⟨k, A, budget, ?_, ?_⟩
  · intro i t ht
    simpa only [Nat.cast_pow] using inside i t ht
  · rw [←product, ←mul_assoc, mul_comm ((q:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right bp (Finset.prod_nonneg (fun i _ => vp i))).trans counts)
      (by positivity)

end AlmostNets
