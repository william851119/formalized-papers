import NearlyEven.Basic
import NearlyEven.BitProduct

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy Real
open scoped Classical
noncomputable section

/-- The fixed data of Definition 2.1. Tape coordinates ignored by an
instance (edges inside X and vertex bits on X) may be sampled independently. -/
structure Instance (V : Type) [Fintype V] [DecidableEq V] (p : ℝ) (n : ℕ) where
  X : Finset V
  B : Finset V
  disjoint : Disjoint X B
  cover : X ∪ B = univ
  size_X : X.card ≤ n^2
  size_B : B.card = n
  F : Finset (Finset V)
  subsets : ∀ U∈F, U ⊆ X
  family_bound : (F.card:ℝ) ≤ exp ((n:ℝ)^(3/4:ℝ))
  base : SimpleGraph V
  rate : V → ℝ
  low : ∀ v,min p (1-p) ≤ rate v
  high : ∀ v,rate v ≤ max p (1-p)
  p_nonneg : 0 ≤ p
  p_le_one : p ≤ 1

namespace Instance
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ} (J : Instance V p n)

def rates : Coord V → ℝ := Sum.elim (fun _=>p) J.rate

theorem rates_nonneg (c : Coord V) : 0≤J.rates c := by
  cases c with
  | inl => exact J.p_nonneg
  | inr v => exact (le_min J.p_nonneg (sub_nonneg.mpr J.p_le_one)).trans (J.low v)

theorem rates_le_one (c : Coord V) : J.rates c≤1 := by
  cases c with
  | inl => exact J.p_le_one
  | inr v => exact (J.high v).trans (max_le J.p_le_one (by linarith [J.p_nonneg]))

def law := bitPi J.rates J.rates_nonneg J.rates_le_one

def graph (ω : Coord V → Bit) : SimpleGraph V where
  Adj x y := if x∈J.X ∧ y∈J.X then J.base.Adj x y else (decode (fun e=>ω (.inl e))).Adj x y
  symm := ⟨fun x y => by
    by_cases xmem : x∈J.X <;> by_cases ymem : y∈J.X <;> simp only [xmem,ymem,if_true,if_false,
      and_self,true_and,false_and] <;> exact SimpleGraph.Adj.symm⟩
  loopless := ⟨fun x => by by_cases hx : x∈J.X <;> simp [hx]⟩

def labels (ω : Coord V → Bit) (U : Finset V) (w : V) : Bit :=
  if w∈U then 1 else labelAfter (J.graph ω) (fun v=>ω (.inr v)) (J.X \ U) w

def fails (ω : Coord V → Bit) : Prop := ∃ U∈J.F,
  stateParity (J.graph ω) (U∪J.B) (J.labels ω U) = 0 ∧
    ¬Good (J.graph ω) (U∪J.B) (J.labels ω U)

def failureProbability := prob J.law J.fails

include J in
theorem card_vertices : Fintype.card V ≤ n^2+n := by
  have eq := card_union_of_disjoint J.disjoint
  rw [J.cover,card_univ,J.size_B] at eq
  have bound := J.size_X
  omega

end Instance

def failureValues (p : ℝ) (n : ℕ) : Set ℝ :=
  {t | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (J : Instance V p n), t=J.failureProbability}

def failureRate (p : ℝ) (n : ℕ) : ℝ := sSup (insert 0 (failureValues p n))

theorem failureRate_le {p c : ℝ} {n : ℕ} (zero : 0≤c)
    (cap : ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Instance V p n), J.failureProbability ≤ c) :
    failureRate p n ≤ c := by
  apply csSup_le (Set.insert_nonempty ..)
  rintro t (rfl|⟨V,f,d,J,rfl⟩)
  · exact zero
  · exact cap V J

theorem failureRate_bounded (p : ℝ) (n : ℕ) : BddAbove (insert 0 (failureValues p n)) := by
  refine ⟨1,?_⟩
  rintro t (rfl|⟨V,f,d,J,rfl⟩)
  · norm_num
  · exact prob_le_one ..

theorem failureRate_nonneg (p : ℝ) (n : ℕ) : 0 ≤ failureRate p n :=
  le_csSup (failureRate_bounded p n) (Set.mem_insert ..)

theorem failureRate_le_one (p : ℝ) (n : ℕ) : failureRate p n ≤ 1 :=
  failureRate_le zero_le_one (fun _ _ _ _ => prob_le_one ..)

theorem Instance.le_failureRate {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ}
    (J : Instance V p n) : J.failureProbability ≤ failureRate p n :=
  le_csSup (failureRate_bounded p n) (Set.mem_insert_of_mem _ ⟨V,inferInstance,inferInstance,J,rfl⟩)

end
end NearlyEven
