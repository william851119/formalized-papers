import Oddtown.Cube
import Oddtown.FourierBasic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Oddtown
open Finset Matrix Module Submodule
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {J : Type*} [Fintype J] [DecidableEq J]

/-- The supports whose image under the transposed matrix is binary. -/
def binarySupports {I : Type*} [Fintype I] (L : Matrix I J (ZMod p)) : Finset (Finset I) := by
  classical
  exact univ.filter (fun U => ∀ j, rowSum L U j=0 ∨ rowSum L U j=1)

/-- Normalize a basis for the row space on its pivot columns. A binary
row has binary basis coefficients, read directly at the pivots. -/
theorem pivot_normalization (V : Submodule (ZMod p) (J→ZMod p)) :
    ∃ (T : Finset J) (L : Matrix ↥T J (ZMod p)), T.card=finrank (ZMod p) V ∧
      (∀ x : V, (∀ j, x.val j=0 ∨ x.val j=1) →
        rowSum L (univ.filter (fun i : T => x.val i.val=1))=x.val) := by
  obtain ⟨T,size,pivot⟩ := pivot_coordinates V
  let proj : V →ₗ[ZMod p] (↥T → ZMod p) := LinearMap.pi (fun i => (LinearMap.proj i.val).comp V.subtype)
  have inj : Function.Injective proj := by
    intro x y eq
    exact pivot x y (fun j hj => congrFun eq ⟨j,hj⟩)
  have dim : finrank (ZMod p) V=finrank (ZMod p) (↥T→ZMod p) :=
    (LinearMap.finrank_le_finrank_of_injective inj).antisymm (by simpa using size)
  let e := proj.linearEquivOfInjective inj dim
  let L (i : T) : J→ ZMod p := (e.symm (Pi.single i 1)).val
  refine ⟨T,L,by simpa using dim.symm,?_⟩
  intro x binary
  let U := univ.filter (fun i : T => x.val i.val=1)
  have eq : ∑ i∈U, Pi.single i (1:ZMod p) = e x := by
    ext j
    change (∑ i∈U, Pi.single i (1:ZMod p)) j = x.val j.val
    rw [Finset.sum_apply]
    rcases binary j.val with zero|one
    · rw [zero]
      apply sum_eq_zero
      intro i hi
      have ne : j≠i := fun eq => zero_ne_one (zero.symm.trans (eq ▸ (mem_filter.mp hi).2))
      simp [Pi.single_eq_of_ne ne]
    · rw [one]
      have h : j∈U := mem_filter.mpr ⟨mem_univ _,one⟩
      rw [sum_eq_single j (fun i _ ne => Pi.single_eq_of_ne ne.symm _) (fun out => (out h).elim)]
      simp
  have back := congrArg e.symm eq
  rw [map_sum,LinearEquiv.symm_apply_apply] at back
  simpa only [rowSum,L,Submodule.coe_sum] using congrArg Subtype.val back

/-- The rank-to-probability reduction in Lemma 3.3 with all row and
column distinctness assumptions explicit. -/
theorem normalize_binary_rows {K : Type*} [Fintype K] (M : Matrix K J (ZMod p))
    (binary : ∀ k j, M k j=0 ∨ M k j=1) (rows : Function.Injective M)
    (cols : Function.Injective (fun j k => M k j)) :
    ∃ (T : Finset J) (L : Matrix ↥T J (ZMod p)),
      T.card=finrank (ZMod p) (span (ZMod p) (Set.range M)) ∧
      Function.Injective (fun j i => L i j) ∧ Fintype.card K ≤ (binarySupports L).card := by
  classical
  let V := span (ZMod p) (Set.range M)
  obtain ⟨T,L,d,decode⟩ := pivot_normalization V
  let enc (k : K) := univ.filter (fun i : T => M k i.val=1)
  have dec (k : K) : rowSum L (enc k)=M k := decode ⟨M k,subset_span (Set.mem_range_self k)⟩ (binary k)
  refine ⟨T,L,d,?_,?_⟩
  · intro j j' eq
    apply cols
    funext k
    change M k j=M k j'
    rw [←dec k]
    simp only [rowSum,Finset.sum_apply]
    exact sum_congr rfl (fun i _ => congrFun eq i)
  · rw [←card_univ (α:=K)]
    apply card_le_card_of_injOn enc
    · intro k _
      exact mem_filter.mpr ⟨mem_univ _,fun j => dec k ▸ binary k j⟩
    · intro k _ l _ eq
      exact rows ((dec k).symm.trans ((congrArg (rowSum L) eq).trans (dec l)))

end
end Oddtown
