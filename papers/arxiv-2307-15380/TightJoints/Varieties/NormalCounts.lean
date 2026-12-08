import TightJoints.Varieties.Hilbert
import TightJoints.Varieties.Incidences
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace TightJoints.Varieties
open Curves Module Finset Filter Real
open scoped Classical Topology
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ}

namespace Variety
variable (V : Variety K d)

def factor (n : ℕ) : ℝ := (V.dim.factorial:ℝ)/((n:ℝ)+1)^V.dim

theorem factor_pos (n : ℕ) : 0<V.factor n := by unfold factor; positivity

theorem norm_capacity : Tendsto (fun n => V.factor n*V.dimension (n+1)) atTop (𝓝 (V.degree:ℝ)) := by
  have h := (V.hilbert_scale 1).const_mul (V.dim.factorial:ℝ)
  have pos : (V.dim.factorial:ℝ)≠0 := by positivity
  rw [show (V.dim.factorial:ℝ)*(V.degree/V.dim.factorial)=(V.degree:ℝ) by field_simp] at h
  exact h.congr (fun n => by unfold factor; ring)

theorem norm_layer : Tendsto (fun n => V.factor n*(V.dimension (n+1)-V.dimension n:ℕ)) atTop (𝓝 0) := by
  have h := V.hilbert_layer.const_mul (V.dim.factorial:ℝ)
  rw [mul_zero] at h
  exact h.congr (fun n => by unfold factor; ring)

end Variety
namespace Incidences
variable {V : L→Variety K d} (C : Incidences V P)

def normCount (tag : P→ℕ) (n : ℕ) (a : P→ℤ) (p : P) (l : L) : ℝ :=
  (V l).factor n*C.count tag a (n+1) p l

theorem norm_nonneg (tag : P→ℕ) (n : ℕ) (a : P→ℤ) (p : P) (l : L) : 0≤C.normCount tag n a p l :=
  mul_nonneg ((V l).factor_pos n).le (by positivity)

theorem norm_sum [Fintype P] (tag : P→ℕ) (ht : Function.Injective tag)
    (n : ℕ) (a : P→ℤ) (l : L) :
    (∑ p,C.normCount tag n a p l)≤ (V l).factor n*(V l).dimension (n+1) := by
  simp only [normCount,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ ((V l).factor_pos n).le
  exact_mod_cast C.capacity tag ht a (n+1) l

theorem norm_box [Fintype P] [Fintype L] (tag : P→ℕ) (ht : Function.Injective tag) :
    ∀ᶠ n : ℕ in atTop, ∀a p,C.normCount tag n a p∈
      Set.Icc (0 : L→ℝ) (fun l => (V l).degree+1) := by
  have good (l : L) := ((V l).norm_capacity.eventually_lt_const (show ((V l).degree:ℝ)<(V l).degree+1 by linarith))
  filter_upwards [Filter.eventually_all.mpr good] with n hn
  intro a p
  refine ⟨C.norm_nonneg tag n a p,fun l => ?_⟩
  exact ((single_le_sum (f:=fun j => C.normCount tag n a j l) (fun j _ => C.norm_nonneg tag n a j l)
    (mem_univ p)).trans (C.norm_sum tag ht n a l)).trans (hn l).le

end Incidences
end
end TightJoints.Varieties
