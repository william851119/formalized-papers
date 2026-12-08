import BrownErdosSos.ConflictExpectation

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r t N : ℕ}

def tupleConstant (V : Type*) [Fintype V] (q : ℕ) : ℝ :=
  ((q*Fintype.card V)^(q*Fintype.card V):ℕ)

def easyCoefficient (B : Graph V) (a : ℕ) (Λ δ : ℝ) : ℝ :=
  ∑q : Arity a,(Fintype.card (ConflictCode B q.val):ℝ)*
    (tupleConstant V q.val*(Λ*δ)^q.val/δ^(q.val*B.card))

def hardCoefficient (B : Graph V) (a : ℕ) (Λ : ℝ) : ℝ :=
  ∑q : Arity a,(Fintype.card (ConflictCode B q.val):ℝ)*(tupleConstant V q.val*Λ^q.val)

def Saving (B : Graph V) (t : ℕ) {q : ℕ} (F : Fin q→Transversal V N) : Prop :=
  t*q-t+1≤vertexOverlap F ∨ (t*q-t≤vertexOverlap F ∧ dangerousOverlap B F≤q-2)

theorem hardCoefficient_nonneg (B : Graph V) (a : ℕ) {Λ : ℝ} (hn : 0≤Λ) :
    0≤hardCoefficient B a Λ := sum_nonneg fun _ _=>mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn _))

/-- Equations (9) and (10). A large vertex overlap saves a power of N.
At the critical vertex count the dangerous-set overlap instead saves two
powers of δ, with a coefficient independent of δ. -/
theorem expected_conflicts_le (S : Seed V r t) (a b : ℕ) (Λ δ : ℝ)
    (posΛ : 0<Λ) (posδ : 0<δ) (one : δ≤1) (posN : 0<N) (ht : 0<t)
    (fit : t≤Fintype.card V) (large : a*Fintype.card V≤N)
    (valid : mapRate (Λ*δ) δ (dangerous S b).card (Fintype.card V) t N≤1)
    (classify : ∀q,2≤q → q≤a → ∀(F : Fin q→Transversal V N) c,Recorded S a b F c →
      Saving (dangerous S b) t F) :
    let B := dangerous S b
    let ρ := mapRate (Λ*δ) δ B.card (Fintype.card V) t N
    average (sampleRate B N ρ δ) (fun ω=>(conflicts S a b (selected B ω)).card)≤
      easyCoefficient B a Λ δ*(N:ℝ)^(t-1)+hardCoefficient B a Λ*δ^2*(N:ℝ)^t := by
  classical
  intro B ρ
  have nn : (0:ℝ)<N := by exact_mod_cast posN
  have cpos := mul_pos posΛ posδ
  have valid' (z : Atom B N) : 0≤sampleRate B N ρ δ z ∧ sampleRate B N ρ δ z≤1 := by
    cases z with
    | inl f => exact ⟨div_nonneg cpos.le (mul_nonneg (pow_nonneg posδ.le _) (pow_nonneg nn.le _)),valid⟩
    | inr z => exact ⟨posδ.le,one⟩
  rw [conflict_expectation]
  dsimp only [easyCoefficient,hardCoefficient]
  simp only [sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  obtain ⟨lo,hi⟩ := mem_Icc.mp q.prop
  have enough := (Nat.mul_le_mul_right (Fintype.card V) hi).trans large
  let A := tupleConstant V q.val*(Λ*δ)^q.val/δ^(q.val*B.card)
  let H := tupleConstant V q.val*Λ^q.val
  have bound (c : ConflictCode B q.val) :
      (∑F : Fin q.val→Transversal V N,if Recorded S a b F c then tupleProbability B ρ δ F else 0)≤
        A*(N:ℝ)^(t-1)+H*δ^2*(N:ℝ)^t := by
    apply (two_class_bound S a b q.val c ρ δ valid' (t*q.val-t+1) (q.val*B.card)
      (t*q.val-t) (q.val-2) ?_).trans
    · apply add_le_add
      · apply (fact3_15 B cpos.le posδ one posN enough fit (t*q.val-t+1) (q.val*B.card)).trans
        apply le_of_eq
        change A*((N:ℝ)^(t*q.val)/(N:ℝ)^(t*q.val-t+1))=_
        have qt : t≤t*q.val := Nat.le_mul_of_pos_right t (by omega)
        have ex : t*q.val=(t*q.val-t+1)+(t-1) := by omega
        conv_lhs => enter [2,1,2]; rw [ex]
        rw [pow_add]
        field_simp
      · apply (fact3_15 B cpos.le posδ one posN enough fit (t*q.val-t) (q.val-2)).trans
        apply le_of_eq
        change tupleConstant V q.val*(Λ*δ)^q.val/δ^(q.val-2)*((N:ℝ)^(t*q.val)/(N:ℝ)^(t*q.val-t))=_
        have qt : t≤t*q.val := Nat.le_mul_of_pos_right t (by omega)
        have powerN : (N:ℝ)^(t*q.val)=(N:ℝ)^(t*q.val-t)*(N:ℝ)^t := by rw [←pow_add,Nat.sub_add_cancel qt]
        have powerδ : δ^q.val=δ^(q.val-2)*δ^2 := by rw [←pow_add,Nat.sub_add_cancel lo]
        rw [mul_pow,powerN,powerδ]
        dsimp only [H]
        field_simp
    · intro F rec
      rcases classify q.val lo hi F c rec with easy|hard
      · left
        have used := usedMarks_add_overlap B F
        have cap : dangerousOverlap B F≤q.val*B.card := by omega
        exact mem_filter.mpr ⟨mem_univ _,rec.1,easy,cap⟩
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,rec.1,hard⟩)
  have sum := sum_le_sum (s:=univ) fun c _=>bound c
  apply sum.trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul,A,H]
  ring

end
end BrownErdosSos.Alteration
