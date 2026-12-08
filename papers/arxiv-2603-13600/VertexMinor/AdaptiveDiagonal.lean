import VertexMinor.FairMasks
import VertexMinor.FairCorrelation

namespace VertexMinor.Bipartite
open EvenDegeneracy.Random CliquePowers.Entropy Finset
open scoped Classical symmDiff
noncomputable section
variable {r : ℕ}
abbrev Diag (r : ℕ) := Fin r → Bit

/-- The offset at a candidate pivot can depend on earlier diagonal bits. -/
def Past (c : Diag r → Diag r) : Prop :=
  ∀ (i : Fin r) (x y : Diag r), (∀ j : Fin r, j < i → x j = y j) → c x i = c y i

def scramble (c : Diag r → Diag r) (past : Past c) : Diag r ≃ Diag r :=
  Equiv.ofBijective (fun x => x+c x) (Finite.injective_iff_bijective.mp (by
    intro x y same
    have agree (n : ℕ) : ∀ i : Fin r, i.val=n → x i=y i := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro i hi
        have earlier (j : Fin r) (lt : j < i) : x j=y j := ih j.val (hi ▸ lt) j rfl
        have h := congrFun same i
        change x i+c x i=y i+c y i at h
        rwa [past i x y earlier,add_left_inj] at h
    exact funext (fun i => agree i.val i rfl)))

def successes (J : Finset (Fin r)) (c : Diag r→Diag r) (x : Diag r) : Finset (Fin r) :=
  J.filter (fun i => x i+c x i=1)

private theorem product_hits (S : Finset (Fin r)) (x : Diag r) (z : ℝ) :
    z^(S.filter (fun i => x i=1)).card=∏ i : Fin r,if i∈S ∧ x i=1 then z else 1 := by
  rw [←prod_filter]
  rw [prod_const]
  have eq : (univ.filter (fun i : Fin r => i∈S ∧ x i=1))=S.filter (fun i => x i=1) := by
    ext i
    simp
  rw [eq]

/-- A uniform diagonal has independent fair pivot bits after any triangular
change of the preceding bits. -/
theorem diagonal_moment (S : Finset (Fin r)) (z : ℝ) :
    (∑ x : Diag r,(iidBits (1/2) (by norm_num) (by norm_num) (Fin r)).mass x *
      z^(S.filter (fun i => x i=1)).card) = ((1+z)/2)^S.card := by
  let f (i : Fin r) (b : Bit) := bitMass (1/2) b * if i∈S ∧ b=1 then z else 1
  have factor (i : Fin r) : (∑ b,f i b) = if i∈S then (1+z)/2 else 1 := by
    by_cases h : i∈S <;> rw [bit_sum] <;> simp [f,h,bitMass]
    ring
  simp only [product_hits,iidBits,←prod_mul_distrib]
  change (∑ x : Diag r,∏ i,f i (x i))=_
  rw [←Fintype.prod_sum]
  simp [factor,prod_ite_mem,div_pow]

theorem success_distance (J T : Finset (Fin r)) (a b : Diag r→Diag r) (pa : Past a) (pb : Past b)
    {z : ℝ} (hz : 0≤z) (one : z≤1) :
    (∑ x : Diag r,(iidBits (1/2) (by norm_num) (by norm_num) (Fin r)).mass x *
      z^((successes J a x) ∆ (successes T b x)).card) ≤ ((1+z)/2)^(J∆T).card := by
  let c (x : Diag r) (i : Fin r) := if i∈J then a x i else b x i
  have past : Past c := fun i x y earlier => by dsimp [c]; rw [pa i x y earlier,pb i x y earlier]
  let e := scramble c past
  have sub (x : Diag r) : (J∆T).filter (fun i => e x i=1) ⊆ successes J a x ∆ successes T b x := by
    intro i hi
    obtain ⟨side,hit⟩ := mem_filter.mp hi
    have form : e x = x + c x := rfl
    rw [form] at hit
    change x i+(if i∈J then a x i else b x i)=1 at hit
    by_cases j : i∈J <;> by_cases t : i∈T <;> simp_all [mem_symmDiff,successes]
  calc _ ≤ ∑ x : Diag r,(iidBits (1/2) (by norm_num) (by norm_num) (Fin r)).mass x *
             z^((J∆T).filter (fun i => e x i=1)).card := by
          apply sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ ((iidBits ..).nonneg x)
          exact pow_le_pow_of_le_one hz one (card_le_card (sub x))
       _ = _ := by
          have perm := Equiv.sum_comp e (fun y : Diag r =>
            (iidBits (1/2) (by norm_num) (by norm_num) (Fin r)).mass y *
              z^((J∆T).filter (fun i => y i=1)).card)
          simp only [Fair.half_mass] at perm ⊢
          rw [perm]
          simpa only [Fair.half_mass] using diagonal_moment (J∆T) z

end
end VertexMinor.Bipartite
