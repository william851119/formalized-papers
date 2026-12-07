import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace AlmostNets

abbrev Point (d : ℕ) := Fin d → ℝ

def UnitCube {d : ℕ} (x : Point d) : Prop := ∀ i, x i ∈ Set.Icc 0 1

def HalfOpenCube {d : ℕ} (x : Point d) : Prop := ∀ i, x i ∈ Set.Ico 0 1

theorem HalfOpenCube.closed {d : ℕ} {x : Point d} (h : HalfOpenCube x) : UnitCube x :=
  fun i ↦ ⟨(h i).1, (h i).2.le⟩

structure BasicBox (q d : ℕ) where
  depth : Fin d → ℕ
  address : ∀ i, Fin (q ^ depth i)

namespace BasicBox
variable {q d : ℕ}

def carrier (B : BasicBox q d) : Set (Point d) :=
  {x | ∀ i, x i ∈ Set.Ico ((B.address i : ℝ) / (q : ℝ) ^ B.depth i)
    (((B.address i : ℝ) + 1) / (q : ℝ) ^ B.depth i)}

def level (B : BasicBox q d) : ℕ := ∑ i, B.depth i

noncomputable def volume (B : BasicBox q d) : ℝ := ∏ i, ((q : ℝ)^B.depth i)⁻¹

theorem volume_eq (B : BasicBox q d) : B.volume = ((q : ℝ)^B.level)⁻¹ := by
  simp only [volume, level, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]

theorem volume_eq_iff_level (B : BasicBox q d) (hq : 2 ≤ q) (n : ℕ) :
    B.volume = ((q : ℝ)^n)⁻¹ ↔ B.level = n := by
  rw [volume_eq, inv_inj]
  have h : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  exact (pow_right_injective₀ (zero_lt_one.trans h) h.ne').eq_iff

noncomputable def count (B : BasicBox q d) (P : Finset (Point d)) : ℕ := by
  classical exact (P.filter (· ∈ B.carrier)).card

end BasicBox

structure IsAlmostNet {d : ℕ} (q n : ℕ) (m ε : ℝ) (P : Finset (Point d)) : Prop where
  unitCube : ∀ x ∈ P, UnitCube x
  size : (P.card : ℝ) = (q : ℝ)^n * m
  boxes : ∀ B : BasicBox q d, B.level = n →
    (1-ε)*m ≤ B.count P ∧ (B.count P : ℝ) ≤ (1+ε)*m

theorem IsAlmostNet.mono {d q n : ℕ} {m ε η : ℝ} {P : Finset (Point d)}
    (h : IsAlmostNet q n m ε P) (hm : 0 ≤ m) (hε : ε ≤ η) : IsAlmostNet q n m η P := by
  refine ⟨h.unitCube,h.size,fun B hn ↦ ?_⟩
  obtain ⟨lo,hi⟩ := h.boxes B hn
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hε) hm]

theorem exact_net_iff {d q n : ℕ} (m : ℝ) (P : Finset (Point d)) :
    IsAlmostNet q n m 0 P ↔ (∀ x ∈ P, UnitCube x) ∧
      (P.card : ℝ) = (q : ℝ)^n * m ∧
      ∀ B : BasicBox q d, B.level = n → (B.count P : ℝ) = m := by
  constructor
  · intro h
    refine ⟨h.unitCube,h.size,fun B hn ↦ ?_⟩
    have bounds := h.boxes B hn
    simp only [sub_zero,add_zero,one_mul] at bounds
    exact le_antisymm bounds.2 bounds.1
  · rintro ⟨cube,size,count⟩
    exact ⟨cube,size,fun B hn ↦ by simp [count B hn]⟩

end AlmostNets
