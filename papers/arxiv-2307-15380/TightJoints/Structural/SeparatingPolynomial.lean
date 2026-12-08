import TightJoints.Structural.PartialJets
import TightJoints.Structural.RecordedVanishing

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya Finset Filter
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

theorem uniform_stopping_time {n k : ℕ} (hk : k≤n) (o : P→ℕ) :
    ∃ t,t≤(n+1)*Fintype.card P ∧ ∀p,visits n (fun _ => 1) o t p=k := by
  let τ := (k:ℝ)-1-n
  refine ⟨scoreCut n (fun _ => 1) τ,scoreCut_le ..,fun p => ?_⟩
  rw [visits_at_scoreCut]
  let j : Fin (n+1) := ⟨k,by omega⟩
  have eq : (univ.filter (fun s : Fin (n+1) => priority n 1 s.val≤τ))=Iio j := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_Iio,priority,div_one]
    change (s.val:ℝ)-n≤(k:ℝ)-1-n ↔ s.val<k
    rw [Nat.lt_iff_add_one_le,←Nat.cast_le (α:=ℝ),Nat.cast_add_one]
    constructor <;> intro h <;> linarith
  rw [eq,Fin.card_Iio]

/-- A polynomial obeys the stopped conditions at the specified joint and all
recorded conditions at every other joint. -/
def Separates (n : ℕ) (o : P→ℕ) (p : P) (t : ℕ) (f : Poly (Fin d) K) : Prop :=
  f≠0 ∧ f.totalDegree≤n ∧ ∀q,∀a∈recordedTests C n (fun _ => 1) o q
    (if q=p then t else (n+1)*Fintype.card P),C.jet q a f=0

/-- Lemma 4.4, for any stopping time whose visit counts are the ceiling in
the statement. The polynomial can be taken independently of the tie order. -/
theorem lemma4_4 {M ε : ℝ} (tight : Tight C M) (hd : 0<d) (eps : 0<ε)
    (small : ε<1) (p : P) : ∀ᶠ n : ℕ in atTop,
      (∀o : P→ℕ,∃ t,t≤(n+1)*Fintype.card P ∧ ∀q,visits n (fun _ => 1) o t q=⌈((1-ε)*d/M)*n⌉₊) ∧
      ∃ f : Poly (Fin d) K, ∀(o : P→ℕ) (t : ℕ),
        (∀q,visits n (fun _ => 1) o t q=⌈((1-ε)*d/M)*n⌉₊) → Separates (C:=C) n o p t f := by
  let r := (1-ε)*d/M
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have mp : 0<M := dp.trans_le tight.range
  have le : r≤1 := (div_le_one mp).mpr ((mul_le_of_le_one_left dp.le (by linarith)).trans tight.range)
  filter_upwards [exists_partial_polynomial tight hd eps small p] with n h
  let k := ⌈r*n⌉₊
  have kn : k≤n := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right le (Nat.cast_nonneg n))
  obtain ⟨f,nz,deg,van⟩ := h
  refine ⟨fun o => uniform_stopping_time kn o,⟨f,fun o t ct => ⟨nz,deg,?_⟩⟩⟩
  intro q a ha
  refine van q a (mem_filter.mpr ⟨recorded_subset C n _ (fun _ => one_pos) o q _ ha,?_⟩)
  by_cases hq : q=p
  · subst q
    rw [if_pos rfl] at ha
    obtain ⟨_,s,hs,earlier,_⟩ := mem_filter.mp ha
    exact Or.inr (by simpa only [hs,ct] using (stage_lt_iff_order (fun (_ : P) => one_pos) o p s t).mp earlier)
  · exact Or.inl hq

end
end TightJoints.Structural
