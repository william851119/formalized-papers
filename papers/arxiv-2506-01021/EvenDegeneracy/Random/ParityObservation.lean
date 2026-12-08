import EvenDegeneracy.Random.Observation

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω X : Type*} [Fintype Ω] [Fintype X]

theorem prob_congr_support (P : Law Ω) (E T : Ω→Prop) (eq : ∀o,0<P.mass o → (E o↔T o)) :
    prob P E=prob P T := by
  apply sum_congr rfl
  intro o _
  by_cases pos : 0<P.mass o
  · simp only [eq o pos]
  · have zero := le_antisymm (le_of_not_gt pos) (P.nonneg o)
    simp [zero]

theorem push_positive (P : Law Ω) (g : Ω→X) (o : Ω) (pos : 0<P.mass o) : 0<(push P g).mass (g o) := by
  rw [prob_push,prob]
  exact pos.trans_le ((show P.mass o=if g o=g o then P.mass o else 0 by simp).trans_le
    (single_le_sum (s:=univ) (f:=fun w=>if g w=g o then P.mass w else 0)
      (fun _ _=>by split <;> first | exact P.nonneg _ | exact le_rfl) (mem_univ o)))

/-- Compare two observations through their joint masses with each possible first block. -/
theorem close_conditioned (P : Law Ω) (f : Ω→X) (T E : Ω→Prop)
    (ht : 0<prob P T) (he : 0<prob P E) {δ a b : ℝ}
    (small : δ<1) (ratio : (1-δ)*b≤a)
    (joint : ∀x, a*prob P (fun o=>f o=x ∧ E o) ≤ prob P (fun o=>f o=x ∧ T o) ∧
      prob P (fun o=>f o=x ∧ T o) ≤ b*prob P (fun o=>f o=x ∧ E o)) :
    Close δ (push (condition P T ht) f) (push (condition P E he) f) := by
  have totals : a*prob P E≤prob P T ∧ prob P T≤b*prob P E := by
    rw [prob_sum_fibers P f E,prob_sum_fibers P f T,mul_sum,mul_sum]
    exact ⟨sum_le_sum (fun x _=>(joint x).1),sum_le_sum (fun x _=>(joint x).2)⟩
  have factor : 0≤1-δ := by linarith
  apply close_of_mul_bounds small
  · intro x
    simp only [prob_push,prob_condition,←mul_div_assoc,div_le_div_iff₀ he ht]
    let e := prob P (fun o=>f o=x ∧ E o)
    have epos : 0≤e := prob_nonneg ..
    calc
      _ ≤ (1-δ)*e*(b*prob P E) := mul_le_mul_of_nonneg_left totals.2 (mul_nonneg factor epos)
      _ = ((1-δ)*b)*e*prob P E := by ring
      _ ≤ a*e*prob P E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio epos) he.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (joint x).1 he.le
  · intro x
    simp only [prob_push,prob_condition,←mul_div_assoc,div_le_div_iff₀ ht he]
    let e := prob P (fun o=>f o=x ∧ E o)
    have epos : 0≤e := prob_nonneg ..
    calc
      _ ≤ ((1-δ)*(b*e))*prob P E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (joint x).2 factor) he.le
      _ = e*((1-δ)*b*prob P E) := by ring
      _ ≤ e*(a*prob P E) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio he.le) epos
      _ ≤ _ := mul_le_mul_of_nonneg_left totals.1 epos

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem fixed_bounds {ε : ℝ} (Q : Law (Vector I)) {b : Bit}
    (fixed : FixParityUniform ε Q b) (s : Vector I) :
    let mass := 2/(2:ℝ)^Fintype.card I
    if (∑i,s i)=b then (1-ε)*mass≤Q.mass s ∧ Q.mass s≤(1-ε)⁻¹*mass else Q.mass s=0 := by
  obtain ⟨R,hR,supp,ratio⟩ := fixed
  have val := hR s
  by_cases matchSum : (∑i,s i)=b
  · dsimp only
    rw [if_pos matchSum] at val ⊢
    have pos : 0<R.mass s := by rw [val]; positivity
    have hs : s∈support Q := supp ▸ (mem_support R s).mpr pos
    have bound := ratio s hs
    exact val ▸ ⟨(le_div_iff₀ pos).mp bound.1,(div_le_iff₀ pos).mp bound.2⟩
  · dsimp only
    rw [if_neg matchSum] at val ⊢
    have h : s∉support Q := by rw [supp,mem_support,val]; simp
    exact le_antisymm (le_of_not_gt (fun p=>h ((mem_support Q s).mpr p))) (Q.nonneg s)

/-- Lemma 3.14. Given all observed parities or only their sum, the laws of the first block are 2ε-close. -/
theorem lemma3_14 (P : Law Ω) (f : Ω→X) (z : Ω→Vector I) (ind : Independent P f z)
    (shift : X→Vector I) {ε : ℝ} (small : ε<1/2) {b : Bit} (fixed : FixParityUniform ε (push P z) b)
    (y : Vector I) (ht : 0<prob P (fun o=>shift (f o)+z o=y))
    (he : 0<prob P (fun o=>(∑i,(shift (f o)+z o) i)=∑i,y i)) :
    Close (2*ε) (push (condition P (fun o=>shift (f o)+z o=y) ht) f)
      (push (condition P (fun o=>(∑i,(shift (f o)+z o) i)=∑i,y i) he) f) := by
  let C : ℝ := 2/(2:ℝ)^Fintype.card I
  have cp : 0<C := by dsimp [C]; positivity
  have ep : 0<1-ε := by linarith
  have bounds := fixed_bounds (push P z) fixed
  have almost (o) (pos : 0<P.mass o) : (∑i,z o i)=b := by
    by_contra ne
    have zero := bounds (z o)
    simp only [ne,if_false] at zero
    exact (ne_of_gt (push_positive P z o pos)) zero
  have ratio : (1-2*ε)*((1-ε)⁻¹*C) ≤ (1-ε)*C := by
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ cp.le
    rw [←div_eq_mul_inv,div_le_iff₀ ep]
    nlinarith [sq_nonneg ε]
  apply close_conditioned P f _ _ ht he (by linarith) ratio
  intro x
  rw [translated_fiber P f z ind shift y x]
  have base := bounds (y-shift x)
  simp only [Pi.sub_apply,sum_sub_distrib] at base
  by_cases yes : (∑i,y i)-(∑i,shift x i)=b
  · rw [if_pos yes] at base
    have key : (∑i,shift x i)+b=∑i,y i := by rw [←yes]; abel
    have eq : prob P (fun o=>f o=x ∧ (∑i,(shift (f o)+z o) i)=∑i,y i) = (push P f).mass x := by
      rw [prob_push]
      apply prob_congr_support
      intro o pos
      exact ⟨And.left,fun h=>⟨h,by simp only [Pi.add_apply,sum_add_distrib,h,almost o pos,key]⟩⟩
    rw [eq]
    exact ⟨(mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left base.1 ((push P f).nonneg x)),
      (mul_le_mul_of_nonneg_left base.2 ((push P f).nonneg x)).trans_eq (mul_comm ..)⟩
  · rw [if_neg yes] at base
    have empty : prob P (fun o=>f o=x ∧ (∑i,(shift (f o)+z o) i)=∑i,y i) = 0 := by
      calc
        _ = prob P (fun _=>False) := by
          apply prob_congr_support
          intro o pos
          refine iff_false_intro (fun ⟨h,hs⟩=>yes ?_)
          simp only [Pi.add_apply,sum_add_distrib,h,almost o pos] at hs
          rw [←hs]; abel
        _ = 0 := by simp [prob]
    rw [empty,base]
    simp

end
end EvenDegeneracy.Random
