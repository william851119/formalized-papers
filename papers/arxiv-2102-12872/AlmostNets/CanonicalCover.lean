import AlmostNets.GoodPairs
import Mathlib.Order.Interval.Set.LinearOrder

namespace AlmostNets
open scoped Classical
noncomputable section
variable {q t d : ℕ} [Fact q.Prime]

private def digitCell (q k a : ℕ) : Set ℝ :=
  Set.Ico ((a:ℝ)/(q:ℝ)^k) (((a:ℝ)+1)/(q:ℝ)^k)

private theorem left_lt_right (q k a : ℕ) [Fact q.Prime] :
    (a:ℝ)/(q:ℝ)^k<((a:ℝ)+1)/(q:ℝ)^k := by
  have qp : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  exact div_lt_div_of_pos_right (by linarith) (pow_pos qp _)

private theorem cellAncestor (q : ℕ) [Fact q.Prime] (j e a : ℕ) :
    digitCell q (j+e) a ⊆ digitCell q j (a/q^e) := by
  have qp : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  have ep : 0<q^e := pow_pos (Fact.out : q.Prime).pos e
  have lo : (a/q^e)*q^e≤a := Nat.div_mul_le_self ..
  have hi : a < (a/q^e+1)*q^e := (Nat.div_lt_iff_lt_mul ep).mp (Nat.lt_succ_self _)
  apply (Set.Ico_subset_Ico_iff (left_lt_right q (j+e) a)).mpr
  rw [pow_add,mul_comm ((q:ℝ)^j),←div_div,←div_div]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply (le_div_iff₀ (pow_pos qp _)).mpr
    exact_mod_cast lo
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ (pow_pos qp _)).mpr
    exact_mod_cast hi

private theorem intersecting_equal_depth (q j a b : ℕ) [Fact q.Prime] {x : ℝ}
    (hx : x∈digitCell q j a) (hy : x∈digitCell q j b) : a=b := by
  have qp : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  have lt₁ : (a:ℝ)<b+1 := (div_lt_div_iff_of_pos_right (pow_pos qp j)).mp (hx.1.trans_lt hy.2)
  have lt₂ : (b:ℝ)<a+1 := (div_lt_div_iff_of_pos_right (pow_pos qp j)).mp (hy.1.trans_lt hx.2)
  have l : a<b+1 := by exact_mod_cast lt₁
  have r : b<a+1 := by exact_mod_cast lt₂
  omega

namespace BasicBox
def canonicalCover (B : BasicBox q d) (t : ℕ) : BasicBox q d where
  depth i := t*B.whole t i
  address i := Fin.cast (pow_mul q t (B.whole t i)).symm (B.coarseAddress t i)

theorem subset_canonicalCover (B : BasicBox q d) (t : ℕ) : B.carrier⊆(B.canonicalCover t).carrier := by
  intro x hx i
  apply cellAncestor q (t*B.whole t i) (B.residualDepth t i) (B.address i).val
  simpa only [whole,residualDepth,Nat.div_add_mod] using hx i

private def corner (B : BasicBox q d) : Point d := fun i => (B.address i:ℝ)/(q:ℝ)^(B.depth i)
private theorem corner_mem (B : BasicBox q d) : B.corner∈B.carrier :=
  fun _ => ⟨le_rfl,left_lt_right _ _ _⟩

private theorem depth_le_of_carrier_subset (B C : BasicBox q d) (h : B.carrier⊆C.carrier) (i : Fin d) :
    C.depth i≤B.depth i := by
  have qp : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  have subset : digitCell q (B.depth i) (B.address i).val ⊆ digitCell q (C.depth i) (C.address i).val := by
    intro y hy
    let x := Function.update B.corner i y
    have mem : x∈B.carrier := by
      intro j
      by_cases e : j=i
      · subst j; simpa [x] using hy
      · simpa [x,Function.update_of_ne e] using B.corner_mem j
    simpa [x] using h mem i
  have bounds := (Set.Ico_subset_Ico_iff (left_lt_right _ _ _)).mp subset
  have widths : 1/(q:ℝ)^(B.depth i) ≤ 1/(q:ℝ)^(C.depth i) := by
    simp only [add_div] at bounds
    linarith [bounds.1,bounds.2]
  apply (pow_le_pow_iff_right₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt : 1<(q:ℝ))).mp
  exact (one_div_le_one_div (pow_pos qp _) (pow_pos qp _)).mp widths

/-- The ancestor obtained by rounding each depth down to a multiple of t is
the smallest canonical box containing the specified real box. -/
theorem canonicalCover_minimal (B C : BasicBox q d) {t : ℕ} (ht : 0<t)
    (canonical : ∀ i,t ∣ C.depth i) (contained : B.carrier⊆C.carrier) :
    (B.canonicalCover t).carrier⊆C.carrier := by
  intro x hx i
  let L := t*B.whole t i
  obtain ⟨j,hj⟩ := canonical i
  have depth := depth_le_of_carrier_subset B C contained i
  have bound : C.depth i≤L := by
    rw [hj]
    apply Nat.mul_le_mul_left
    apply (Nat.le_div_iff_mul_le ht).mpr
    simpa [hj,Nat.mul_comm] using depth
  let a := (B.coarseAddress t i).val
  let v := a/q^(L-C.depth i)
  have upper : digitCell q L a ⊆ digitCell q (C.depth i) v := by
    simpa only [Nat.add_sub_of_le bound] using cellAncestor q (C.depth i) (L-C.depth i) a
  have point := (B.subset_canonicalCover t B.corner_mem) i
  have addr : v=(C.address i).val := intersecting_equal_depth q (C.depth i) _ _
    (upper point) ((contained B.corner_mem) i)
  exact addr ▸ upper (hx i)

end BasicBox
end
end AlmostNets
