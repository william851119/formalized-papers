import BrownErdosSos.TupleEstimate

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N : ℕ}

def average {I : Type*} [Fintype I] (rate : I→ℝ) (value : Finset I→ℝ) :=
  ∑ω∈(univ : Finset I).powerset,Nibble.weight univ rate ω*value ω

theorem average_card {I A : Type*} [Fintype I] (rate : I→ℝ) (U : Finset A)
    (Q : Finset I→Finset A) (sub : ∀ω,Q ω⊆U) :
    average rate (fun ω=>(Q ω).card)=∑a∈U,Nibble.prob univ rate (fun ω=>a∈Q ω) := by
  classical
  unfold average Nibble.prob
  rw [sum_comm (s:=U)]
  apply sum_congr rfl
  intro ω _
  have eq : U.filter (·∈Q ω)=Q ω := by
    ext a
    exact mem_filter.trans ⟨And.right,fun h=>⟨sub ω h,h⟩⟩
  calc _ = ∑_a∈U.filter (·∈Q ω),Nibble.weight univ rate ω := by simp [eq,mul_comm]
       _ = _ := by
         rw [sum_filter]
         apply sum_congr rfl
         intro a _
         by_cases h : a∈Q ω <;> simp [h]

theorem average_selected (B : Graph V) (ρ δ : ℝ) :
    average (sampleRate B N ρ δ) (fun ω=>(selected B ω).card)=(N:ℝ)^Fintype.card V*(ρ*δ^B.card) := by
  rw [average_card _ univ _ (fun _=>subset_univ _)]
  simp [single_probability,Transversal]

/-- The expected number of selected maps equals cNᵗ at the paper's sampling rate. -/
theorem expected_X (B : Graph V) {c δ : ℝ} (hd : 0<δ) (nn : 0<N) {t : ℕ}
    (fit : t≤Fintype.card V) :
    average (sampleRate B N (mapRate c δ B.card (Fintype.card V) t N) δ)
      (fun ω=>(selected B ω).card)=c*(N:ℝ)^t := by
  rw [average_selected]
  have pos : (0:ℝ)<N := by exact_mod_cast nn
  have pow : (N:ℝ)^Fintype.card V=(N:ℝ)^(Fintype.card V-t)*(N:ℝ)^t := by
    rw [←pow_add,Nat.sub_add_cancel fit]
  unfold mapRate
  rw [pow]
  field_simp

/-- Each auxiliary t-set is present with probability δ, regardless of the map coins. -/
theorem expected_Z {r t b : ℕ} (S : Seed V r t) (ρ δ : ℝ) :
    average (sampleRate (dangerous S b) N ρ δ) (fun ω=>ω.toRight.card)=
      (dangerous S b).card*δ*(N:ℝ)^t := by
  let rate := sampleRate (dangerous S b) N ρ δ
  have probZ (z : Mark (dangerous S b) N) : Nibble.prob univ rate (fun ω=>z∈ω.toRight)=δ := by
    have eq : (fun ω : Finset (Atom (dangerous S b) N)=>z∈ω.toRight)=(fun ω=>{Sum.inr z}⊆ω) := by
      funext ω
      simp
    rw [eq,Nibble.prob_all _ _ _ (subset_univ _)]
    simp [rate,sampleRate]
  change average rate _=_
  rw [average_card _ univ _ (fun _=>subset_univ _)]
  simp only [probZ,sum_const,card_univ,mark_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  ring

end
end BrownErdosSos.Alteration
