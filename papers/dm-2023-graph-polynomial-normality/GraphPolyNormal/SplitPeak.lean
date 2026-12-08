import GraphPolyNormal.SplitDelete
import Mathlib.Analysis.SpecialFunctions.Exp

namespace GraphPolyNormal.Match
open SimpleGraph Finset Polynomial
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}

private theorem factorial_first {n m : ℕ} (np : 0<n) (nm : n≤m) :
    m.descFactorial n = m*(m-1).descFactorial (n-1) := by
  cases m <;> cases n <;> first | omega | exact Nat.succ_descFactorial_succ ..

/-- To saturate A, every vertex of A must be matched to a different vertex of B. -/
theorem peak (h : Across G A B) (room : A.card≤B.card) :
    (on G (A∪B)).coeff A.card=(B.card.descFactorial A.card:ℝ) := by
  induction sz : A.card using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    obtain empty|⟨v,hv⟩ := A.eq_empty_or_nonempty
    · subst A; simp [←sz,on_independent h.independent]
    let L := A.erase v
    have szL : L.card+1=A.card := card_erase_add_one hv
    have nonzero := card_pos.mpr ⟨v,hv⟩
    have bpos : 0<B.card := nonzero.trans_le room
    have lv : Across G L B := h.mono (erase_subset ..) Subset.rfl
    rw [split_delete h hv,←sz,←szL,coeff_add,coeff_X_mul,coeff_add,finsetSum_coeff,finsetSum_coeff]
    have gone : (on G (L∪B)).coeff (L.card+1)=0 := coeff_eq_zero_of_natDegree_lt (by have := on_degree_le lv; omega)
    rw [gone,zero_add]
    have inner (w) (hw : w∈A.filter (G.Adj v)) : (on G (L.erase w∪B)).coeff L.card=0 := by
      have wl : w∈L := mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
      exact coeff_eq_zero_of_natDegree_lt ((on_degree_le (lv.mono (erase_subset ..) Subset.rfl)).trans_lt (card_erase_lt_of_mem wl))
    have outer (w) (hw : w∈B) : (on G (L∪B.erase w)).coeff L.card=((B.card-1).descFactorial L.card:ℝ) := by
      have eq := card_erase_of_mem hw
      have fit : L.card≤(B.erase w).card := by omega
      simpa only [eq] using ih L.card (by omega) (lv.mono Subset.rfl (erase_subset ..)) fit rfl
    rw [sum_eq_zero inner,zero_add,sum_congr rfl outer,sum_const,nsmul_eq_mul,←Nat.cast_mul]
    exact congrArg Nat.cast (by simpa only [Nat.add_sub_cancel] using
      (factorial_first (n:=L.card+1) (m:=B.card) (by omega) (by omega)).symm)

def cost (n g : ℝ) := 1+1/g+n/g^2

private theorem factorial_loss {m k : ℕ} {g : ℝ} (gp : 0<g) (fit : k+1≤m)
    (margin : (k:ℝ)+g≤m) : (m.descFactorial k:ℝ)≤m.descFactorial (k+1)/g := by
  apply (le_div_iff₀ gp).mpr
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),mul_comm (m.descFactorial k:ℝ) g]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- The deletion recurrence bounds all layers relative to the top layer.
It permits any further edges inside the smaller side A. -/
theorem partition_bound {N g : ℝ} (gp : 0<g) (h : Across G A B) (cap : (A.card:ℝ)≤N)
    (room : A.card≤B.card) (margin : (A.card:ℝ)+g≤B.card+1) :
    (on G (A∪B)).eval 1≤B.card.descFactorial A.card*(cost N g)^A.card := by
  have N0 : 0≤N := (Nat.cast_nonneg _).trans cap
  let c := cost N g
  have c1 : 1≤c := by dsimp [c,cost]; linarith [one_div_nonneg.mpr gp.le,div_nonneg N0 (sq_nonneg g)]
  induction sz : A.card using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    obtain empty|⟨v,hv⟩ := A.eq_empty_or_nonempty
    · subst A; simp [←sz,on_independent h.independent]
    let L := A.erase v
    have size : L.card+1=A.card := card_erase_add_one hv
    have sizeR : (L.card:ℝ)+1=A.card := by exact_mod_cast size
    have ld : L.card<n := by omega
    have lcap : (L.card:ℝ)≤N := by linarith
    have pa : Across G L B := h.mono (erase_subset ..) Subset.rfl
    let M : ℝ := B.card.descFactorial (L.card+1)
    let pow := c^L.card
    have pow0 : 0≤pow := pow_nonneg (zero_le_one.trans c1) _
    have mg := factorial_loss (m:=B.card) (k:=L.card) gp (by omega) (by linarith)
    have base : (on G (L∪B)).eval 1≤(M/g)*pow :=
      (ih _ ld pa lcap (by omega) (by linarith) rfl).trans (mul_le_mul_of_nonneg_right mg pow0)
    have inner (w) (hw : w∈A.filter (G.Adj v)) : (on G (L.erase w∪B)).eval 1≤(M/g^2)*pow := by
      let T := L.erase w
      have wl : w∈L := mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
      have ts : T.card+1=L.card := card_erase_add_one wl
      have tr : (T.card:ℝ)+1=L.card := by exact_mod_cast ts
      have bound := ih T.card (by omega) (pa.mono (erase_subset ..) Subset.rfl)
        (by change (T.card:ℝ)≤N; linarith) (by change T.card≤B.card; omega)
        (by change (T.card:ℝ)+g≤B.card+1; linarith) rfl
      have mg' := factorial_loss (m:=B.card) (k:=T.card) gp (by omega) (by linarith)
      rw [ts] at mg'
      have rat : (B.card.descFactorial T.card:ℝ)≤M/g^2 := by
        exact mg'.trans ((div_le_div_of_nonneg_right mg gp.le).trans_eq (by rw [div_div,pow_two]))
      exact bound.trans (mul_le_mul rat (pow_le_pow_right₀ c1 (by omega : T.card≤L.card))
        (pow_nonneg (zero_le_one.trans c1) _) (by dsimp [M]; positivity))
    have outer (w) (hw : w∈B) : (on G (L∪B.erase w)).eval 1≤((B.card-1).descFactorial L.card:ℝ)*pow := by
      have eq := card_erase_of_mem hw
      have br : ((B.erase w).card:ℝ)+1=B.card := by exact_mod_cast card_erase_add_one hw
      have bound := ih L.card ld (B:=B.erase w) (pa.mono Subset.rfl (erase_subset ..)) lcap (by omega) (by linarith) rfl
      simpa only [eq] using bound
    have groups := add_le_add (sum_le_sum inner) (sum_le_sum outer)
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at groups
    have many : ((A.filter (G.Adj v)).card:ℝ)≤N := (Nat.cast_le.mpr (card_filter_le ..)).trans cap
    have exactM : (B.card:ℝ)*((B.card-1).descFactorial L.card:ℝ)=M := by
      have nums : B.card*(B.card-1).descFactorial L.card=B.card.descFactorial (L.card+1) := by
        simpa only [Nat.add_sub_cancel] using (factorial_first (n:=L.card+1) (m:=B.card) (by omega) (by omega)).symm
      change _=(B.card.descFactorial (L.card+1):ℝ)
      exact_mod_cast nums
    rw [split_delete h hv,eval_add,eval_mul,eval_X,one_mul,eval_add,eval_finsetSum,eval_finsetSum]
    refine (add_le_add base groups).trans ?_
    calc
      _ ≤ (M/g)*pow+(N*((M/g^2)*pow)+M*pow) := by
        rw [←mul_assoc (B.card:ℝ),exactM]
        exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right many (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) pow0)) le_rfl)
      _ = M*c^(L.card+1) := by rw [pow_succ]; dsimp [c,cost,pow]; ring
      _ = _ := by rw [←sz,←size]

end
end GraphPolyNormal.Match
