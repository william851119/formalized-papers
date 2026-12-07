import ConvexHoles.LocalJets
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace ConvexHoles
open PowerSeries Finset
open scoped Classical
noncomputable section

private theorem kill_jet {k n : ℕ} (h : k≤n) {f : FormalBits}
    (z : constantCoeff f=0) : jet k (f^n)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  exact (pow_dvd_pow PowerSeries.X h).trans (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr z) n)

private theorem raise_selector {k h : ℕ} (fit : k≤2^h) (f : FormalBits) (b : BitField)
    (val : constantCoeff f=b) :
    jet k (f^(2^h))=algebraMap BitField (BitsJet k) b := by
  letI : CharP FormalBits 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R:=BitField)) 2
  have byz : constantCoeff (f-PowerSeries.C b)=0 := by simp [val]
  have killed := kill_jet fit byz
  have eq : f=(f-PowerSeries.C b)+PowerSeries.C b := (sub_add_cancel ..).symm
  conv_lhs => arg 2; lhs; rw [eq]
  rw [add_pow_char_pow, map_add, killed, zero_add, ←map_pow]
  have bpow : b^(2^h)=b := by
    obtain h0|h1 : b=0 ∨ b=1 := by fin_cases b <;> first | left; rfl | right; rfl
    · simp [h0]
    · simp [h1]
  rw [bpow]
  rfl

private theorem jet_sum (k : ℕ) (y : BitsJet k) : y =
    ∑ j : Fin k, jetCoefficients k y j • (jet k PowerSeries.X)^j.val := by
  apply (jetCoefficients k).injective
  funext i
  simp only [map_sum, Finset.sum_apply,map_smul,Pi.smul_apply,←map_pow,jetCoefficients_apply]
  simp [PowerSeries.coeff_X_pow,Fin.val_inj]

/-- Division on one finite jet at a function with residue one can be
performed inside any subalgebra by raising its denominator to a power. -/
theorem jet_local_parameter {s : ℕ} (k : Fin s → ℕ) (S : Subalgebra BitField (JetProduct k))
    (i : Fin s) (a b : JetProduct k) (am : a∈S) (bm : b∈S) (g : FormalBits)
    (ap : a i=jet (k i) PowerSeries.X*b i) (bp : b i=jet (k i) g) (unit : constantCoeff g=1) :
    ∃ u∈S, u i=jet (k i) PowerSeries.X := by
  let n := 2^(k i)
  have pos : 0<n := by dsimp [n]; positivity
  refine ⟨a*b^(n-1), S.mul_mem am (S.pow_mem bm _),?_⟩
  change a i * b i ^(n-1)=_
  rw [ap,mul_assoc,←pow_succ',show n-1+1=n by omega,bp,←map_pow,
    raise_selector (k:=k i) (h:=k i) (Nat.lt_two_pow_self.le) g 1 unit,map_one,mul_one]

/-- Interpolation in a finite product of local jet rings. A function
separating a point on constant terms can be raised to Frobenius power to
isolate the entire component. A local parameter then interpolates all its
higher coefficients. -/
theorem jet_patch {s : ℕ} (k : Fin s → ℕ) (S : Subalgebra BitField (JetProduct k))
    (isolates : ∀ i : Fin s, ∃ f : Fin s → FormalBits, (fun j => jet (k j) (f j))∈S ∧
      ∀ j, constantCoeff (f j)=if j=i then 1 else 0)
    (localParam : ∀ i, ∃ u∈S, u i=jet (k i) PowerSeries.X) : S=⊤ := by
  classical
  let h := ∑ i, k i
  have room (j : Fin s) : k j ≤ 2^h := by
    have step : k j≤h := single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact step.trans Nat.lt_two_pow_self.le
  apply top_unique
  intro y _
  have each (i : Fin s) : Pi.single i (y i)∈S := by
    obtain ⟨f,hf,fval⟩ := isolates i
    obtain ⟨u,hu,ui⟩ := localParam i
    let sel : JetProduct k := (fun j => jet (k j) (f j))^(2^h)
    have selmem : sel∈S := S.pow_mem hf _
    have selval (j : Fin s) : sel j=if j=i then 1 else 0 := by
      change (jet (k j) (f j))^(2^h)=_
      rw [←map_pow,raise_selector (room j) _ _ (fval j)]
      split <;> simp_all
    let val : JetProduct k := ∑ r : Fin (k i), jetCoefficients _ (y i) r • u^r.val
    have valmem : val∈S := S.sum_mem (fun r _ => S.smul_mem (S.pow_mem hu _) _)
    convert S.mul_mem selmem valmem using 1
    ext j
    by_cases e : j=i
    · subst j
      simpa [selval,val,ui] using jet_sum (k i) (y i)
    · simp [selval,e]
  have sum := S.sum_mem (t:=univ) (fun i _ => each i)
  have eq : ∑ i, Pi.single i (y i) = y := by
    funext j; rw [Finset.sum_apply,Finset.sum_eq_single j] <;> simp_all
  rwa [eq] at sum

end
end ConvexHoles
