import ConvexHoles.RiemannJets

namespace ConvexHoles
open Module Submodule Finset WithZero
open scoped WithZero
noncomputable section

variable {P K : Type*} [Field K] [Algebra BitField K]

theorem divisorSpace_mono (v : P → Valuation K ℤᵐ⁰) : Monotone (divisorSpace v) :=
  fun _ _ le _ hx p => (hx p).trans (exp_le_exp.mpr (le p))

theorem divisorDegree_nonnegative (degree : P → ℕ) {D : P →₀ ℤ} (pos : 0≤D) :
    0≤divisorDegree degree D := by
  change 0≤D.sum _
  apply sum_nonneg
  intro p _
  change 0≤(degree p:ℤ)*D p
  exact mul_nonneg (by positivity) (pos p)

private theorem patch_two (v : P → Valuation K ℤᵐ⁰) (degree : P → ℕ) (g : ℕ)
    [∀ D,FiniteDimensional BitField (divisorSpace v D)]
    (rr : ∀ D,2*(g:ℤ)-1≤divisorDegree degree D →
      (finrank BitField (divisorSpace v D):ℤ)=divisorDegree degree D+1-g)
    (D A B : P →₀ ℤ) (large : 2*(g:ℤ)-1≤divisorDegree degree D)
    (na : 0≤A) (nb : 0≤B) (dis : ∀ p,A p=0 ∨ B p=0) :
    divisorSpace v (D+A) ⊔ divisorSpace v (D+B)=divisorSpace v (D+A+B) := by
  have inter : divisorSpace v (D+A) ⊓ divisorSpace v (D+B)=divisorSpace v D := by
    apply le_antisymm
    · rintro x ⟨ha,hb⟩ p
      rcases dis p with zero|zero
      · simpa only [Finsupp.add_apply,zero,add_zero] using ha p
      · simpa only [Finsupp.add_apply,zero,add_zero] using hb p
    · exact le_inf (divisorSpace_mono v (le_add_of_nonneg_right na))
        (divisorSpace_mono v (le_add_of_nonneg_right nb))
  have sub : divisorSpace v (D+A) ⊔ divisorSpace v (D+B)≤divisorSpace v (D+A+B) :=
    sup_le (divisorSpace_mono v (le_add_of_nonneg_right nb))
      (divisorSpace_mono v (by simpa [add_right_comm D A B] using le_add_of_nonneg_right (a:=D+B) na))
  apply Submodule.eq_of_le_of_finrank_eq sub
  have id := Submodule.finrank_sup_add_finrank_inf_eq (divisorSpace v (D+A)) (divisorSpace v (D+B))
  rw [inter] at id
  have a0 := divisorDegree_nonnegative degree na
  have b0 := divisorDegree_nonnegative degree nb
  have r0 := rr D large
  have ra := rr (D+A) (by rw [map_add]; omega)
  have rb := rr (D+B) (by rw [map_add]; omega)
  have rab := rr (D+A+B) (by simp only [map_add]; omega)
  simp only [map_add] at ra rb rab
  omega

/-- Prescribe one principal part at p, using only a sufficiently large
fixed divisor D away from p as compensation. The finite-poles condition
holds for every nonzero element of a function field. -/
theorem prescribe_principal_part (v : P → Valuation K ℤᵐ⁰) (degree : P → ℕ) (g : ℕ)
    [∀ D,FiniteDimensional BitField (divisorSpace v D)]
    (rr : ∀ D,2*(g:ℤ)-1≤divisorDegree degree D →
      (finrank BitField (divisorSpace v D):ℤ)=divisorDegree degree D+1-g)
    (finitePoles : ∀ w : K,∃ C : P →₀ ℤ,0≤C ∧ w∈divisorSpace v C)
    (D : P →₀ ℤ) (effective : 0≤D) (large : 2*(g:ℤ)-1≤divisorDegree degree D)
    (p : P) (away : D p=0) (w : K) :
    ∃ a : K,v p (w-a)≤1 ∧ ∀ q,q≠p → v q a≤exp (D q) := by
  classical
  obtain ⟨C,pos,mem⟩ := finitePoles w
  have pos' (q : P) : 0≤C q := pos q
  let A := Finsupp.single p (C p)
  let B := C.erase p
  have sum : A+B=C := by ext q; by_cases h : q=p <;> simp [A,B,Finsupp.single_apply,Finsupp.erase_apply,h]
  have apos : 0≤A := by intro q; by_cases h : q=p <;> simp [A,h,pos']
  have bpos : 0≤B := by intro q; by_cases h : q=p <;> simp [B,h,pos']
  have dis : ∀ q,A q=0 ∨ B q=0 := by intro q; by_cases h : q=p <;> simp [A,B,Finsupp.single_apply,Finsupp.erase_apply,h]
  have whole := (divisorSpace_mono v (show C≤D+C from le_add_of_nonneg_left effective)) mem
  rw [←sum,←add_assoc,←patch_two v degree g rr D A B large apos bpos dis] at whole
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp whole
  refine ⟨a,?_,?_⟩
  · have : w-a=b := by rw [←e]; abel
    rw [this]
    simpa [B,Finsupp.erase_apply,away] using hb p
  · intro q h
    simpa [A,Finsupp.single_eq_of_ne h] using ha q

/-- Simultaneously prescribe finitely many principal parts outside D. -/
theorem prescribe_principal_parts (v : P → Valuation K ℤᵐ⁰) (degree : P → ℕ) (g : ℕ)
    [∀ D,FiniteDimensional BitField (divisorSpace v D)]
    (rr : ∀ D,2*(g:ℤ)-1≤divisorDegree degree D →
      (finrank BitField (divisorSpace v D):ℤ)=divisorDegree degree D+1-g)
    (finitePoles : ∀ w : K,∃ C : P →₀ ℤ,0≤C ∧ w∈divisorSpace v C)
    (D : P →₀ ℤ) (effective : 0≤D) (large : 2*(g:ℤ)-1≤divisorDegree degree D)
    (S : Finset P) (away : ∀ p∈S,D p=0) (w : P → K) :
    ∃ a : K,(∀ p∈S,v p (w p-a)≤1) ∧ ∀ p,p∉S → v p a≤exp (D p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨a,hit,free⟩ := ih (fun q hq => away q (mem_insert_of_mem hq))
    obtain ⟨b,patch,small⟩ := prescribe_principal_part v degree g rr finitePoles D effective large
      p (away p (mem_insert_self ..)) (w p-a)
    refine ⟨a+b,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|old
      · simpa [sub_add_eq_sub_sub] using patch
      · have vb : v q (-b)≤1 := by simpa [away q hq] using small q (ne_of_mem_of_not_mem old hp)
        rw [show w q-(a+b)=(w q-a)+(-b) by ring]
        exact ((v q).map_add ..).trans (max_le (hit q old) vb)
    · intro q hq
      simp only [mem_insert,not_or] at hq
      exact ((v q).map_add ..).trans (max_le (free q hq.2) (small q hq.1))

end
end ConvexHoles
