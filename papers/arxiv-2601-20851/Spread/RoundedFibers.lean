import Spread.RankVolumes
import Spread.JetRank

namespace Spread
open Filter Kakeya
open scoped Topology Classical
noncomputable section

/-- The source high-jet lattice, with the unrounded real height at every
horizontal exponent. -/
def realHighIndices (s γ n U : ℕ) (v : ℝ) : Finset (Exponent s × ℕ) :=
  indexFibers ((boundedExponents s n).filter fun i => i.degree<n)
    fun i => Finset.Ico (U-i.degree) ⌈v-(i.degree:ℝ)/γ⌉₊

theorem mem_realHighIndices {s γ n U : ℕ} (v : ℝ) (i : Exponent s) (j : ℕ) :
    (i,j) ∈ realHighIndices s γ n U v ↔
      i.degree < n ∧ U ≤ i.degree+j ∧ (j:ℝ) < v-(i.degree:ℝ)/γ := by
  simp only [realHighIndices,mem_indexFibers,Finset.mem_filter,mem_boundedExponents,
    Finset.mem_Ico]
  rw [←Nat.lt_ceil]
  omega

private theorem endpoint_error (γ t : ℕ) (hγ : 0<γ) (v : ℝ) :
    ⌈v-(t:ℝ)/γ⌉₊ ≤ ⌈v⌉₊-t/γ ∧ ⌈v⌉₊-t/γ ≤ ⌈v-(t:ℝ)/γ⌉₊+1 := by
  have gp : (0:ℝ)<γ := by exact_mod_cast hγ
  have lo : ((t/γ:ℕ):ℝ) ≤ (t:ℝ)/γ := Nat.cast_div_le
  have hi : (t:ℝ)/γ ≤ ((t/γ:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ gp).mpr
    have eq := Nat.mod_add_div t γ
    have lt := Nat.mod_lt t hγ
    have hn : t ≤ (t/γ+1)*γ := by rw [Nat.add_mul,one_mul,Nat.mul_comm (t/γ)]; omega
    exact_mod_cast hn
  constructor
  · by_contra! h
    have a := Nat.lt_ceil.mp h
    have b := Nat.le_ceil v
    by_cases le : t/γ≤⌈v⌉₊
    · rw [Nat.cast_sub le] at a
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero] at a
      have more : (⌈v⌉₊:ℝ)<((t/γ:ℕ):ℝ) := by exact_mod_cast (by omega : ⌈v⌉₊<t/γ)
      linarith
  · have bound : ⌈v⌉₊ ≤ ⌈v-(t:ℝ)/γ⌉₊+1+t/γ := by
      apply Nat.ceil_le.mpr
      push_cast
      linarith [Nat.le_ceil (v-(t:ℝ)/γ)]
    omega

theorem real_high_rounding {s γ n U : ℕ} (hγ : 0<γ) (hn : 0<n) (v : ℝ) :
    (realHighIndices s γ n U v).card ≤ (Spread.highIndices s γ n U ⌈v⌉₊).card ∧
    (Spread.highIndices s γ n U ⌈v⌉₊).card ≤ (realHighIndices s γ n U v).card+(n+s-1).choose s := by
  let S := (boundedExponents s n).filter fun i => i.degree<n
  have eq : S = boundedExponents s (n-1) := by ext; simp [S]; omega
  have card : S.card=(n+s-1).choose s := by rw [eq,card_boundedExponents,show n-1+s=n+s-1 by omega]
  simp only [realHighIndices, Spread.highIndices,card_indexFibers,Nat.card_Ico]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have := (endpoint_error γ i.degree hγ v).1
    omega
  · rw [←card,show S.card=∑ _i ∈ S, 1 by simp,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have := (endpoint_error γ i.degree hγ v).2
    omega

/-- Lattice density for the strict, unrounded high constraints of Claim 4.6. -/
theorem real_high_lattice_density (s γ : ℕ) (hγ : 0<γ) {u c : ℝ} (hu : 1≤u) (huc : u≤c) :
    Tendsto (fun n : ℕ =>
      ((realHighIndices s γ n (threshold u n) (c*n)).card:ℝ)/(n:ℝ)^(s+1)) atTop
      (𝓝 (MeasureTheory.volume (localPolytope s γ u c)).toReal) := by
  have positive : 0≤highVolume s γ u c := by
    have k := Nat.one_sub_one_div_cast_nonneg (α:=ℝ) γ
    unfold highVolume
    exact add_nonneg (div_nonneg (sub_nonneg.mpr huc) (by positivity)) (by positivity)
  rw [volume_localPolytope _ _ hγ huc,ENNReal.toReal_ofReal positive]
  have h := high_lattice_limit s γ hγ hu huc
  have hl := h.sub (horizontal_remainder_limit s)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨_,hi⟩ := real_high_rounding (s:=s) (U:=threshold u n) hγ hn (c*n)
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have b := (Nat.cast_le (α:=ℝ)).mpr hi
    push_cast at b
    change ((Spread.highIndices s γ n (threshold u n) ⌈c*(n:ℝ)⌉₊).card:ℝ)-_ ≤ _
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (real_high_rounding hγ hn (c*n)).1) (by positivity)

/-- Scaling the exponent lattice gives the actual real coordinates (vertical first). -/
def scaledExponent {s : ℕ} (n j : ℕ) (i : Exponent s) : ℝ × (Fin s → ℝ) :=
  ((j:ℝ)/n, fun k => (i k:ℝ)/n)

private theorem scaled_horizontal {s : ℕ} (i : Exponent s) (n : ℕ) :
    (∑ k, (scaledExponent n 0 i).2 k) = (i.degree:ℝ)/n := by
  simp only [scaledExponent,div_eq_mul_inv,←Finset.sum_mul,Finsupp.degree_eq_sum,Nat.cast_sum]

theorem test_lattice_membership {s n : ℕ} (hn : 0<n) (u v : ℝ) (i : Exponent s) (j : ℕ) :
    (i,j) ∈ Spread.testIndices s (threshold u n) (threshold v n) ↔
      scaledExponent n j i ∈ testPolytope s u v := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have pos : ∀ k, 0≤(scaledExponent n j i).2 k := fun _ => by dsimp [scaledExponent]; positivity
  have yp : 0≤(scaledExponent n j i).1 := by dsimp [scaledExponent]; positivity
  have sum : (∑ k, (scaledExponent n j i).2 k) = _ := scaled_horizontal i n
  simp only [Spread.mem_testIndices,threshold,Nat.lt_ceil,Nat.cast_add,testPolytope,band,
    Set.mem_setOf_eq,positiveSimplex,Set.mem_Ico,pos,yp,implies_true,true_and,sum]
  change _ ↔ (i.degree:ℝ)/n<u ∧ (j:ℝ)/n<v-(i.degree:ℝ)/n
  rw [div_lt_iff₀ np,lt_sub_iff_add_lt,←add_div,div_lt_iff₀ np]

theorem high_lattice_membership {s γ n : ℕ} (hn : 0<n) (u c : ℝ) (i : Exponent s) (j : ℕ) :
    (i,j) ∈ realHighIndices s γ n (threshold u n) (c*n) ↔
      scaledExponent n j i ∈ localPolytope s γ u c := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have pos : ∀ k, 0≤(scaledExponent n j i).2 k := fun _ => by dsimp [scaledExponent]; positivity
  have sum : (∑ k, (scaledExponent n j i).2 k) = _ := scaled_horizontal i n
  simp only [mem_realHighIndices,threshold,Nat.ceil_le,Nat.cast_add,localPolytope,band,
    Set.mem_setOf_eq,positiveSimplex,Set.mem_Ico,pos,implies_true,true_and,sum]
  change _ ↔ (i.degree:ℝ)/n<1 ∧ u-(i.degree:ℝ)/n≤(j:ℝ)/n ∧ (j:ℝ)/n<c-(i.degree:ℝ)/n/γ
  simp only [div_lt_one np,div_right_comm (i.degree:ℝ) (n:ℝ) (γ:ℝ),le_div_iff₀ np,
    div_lt_iff₀ np,Nat.cast_lt,sub_mul,div_mul_cancel₀ _ np.ne']
  grind

/-- Within the common Taylor kernel, the high line equations are equivalent to
the full equations. In particular the inclusion in the printed proof of 4.6
holds in both directions. -/
theorem real_high_equations {F : Type*} [Field F] {s γ n U : ℕ} {v : ℝ}
    {p : Fin (s+1) → F} {B : Finset (Fin s → F)} {f : Poly (Fin (s+1)) F}
    (low : Vanishes U p f) :
    f ∈ realPointSpace γ n v p B ↔
      ∀ b ∈ B, ∀ e ∈ realHighIndices s γ n U v, lineCoefficient p b e.1 e.2 f=0 := by
  rw [mem_realPointSpace]
  constructor
  · rintro h b hb ⟨i,j⟩ he
    obtain ⟨hi,_,hj⟩ := (mem_realHighIndices ..).mp he
    exact h b hb i hi j hj
  · intro h b hb i hi j hj
    by_cases small : i.degree+j<U
    · exact low_lineCoefficient p b i j U small f low
    · exact h b hb (i,j) ((mem_realHighIndices ..).mpr ⟨hi,by omega,hj⟩)

/-- On the common low-jet subspace, each affected line requires at most one
linear equation for every high exponent in the paper's unrounded lattice. -/
theorem high_line_codimension {F : Type*} [Field F] {s γ n U : ℕ} (hU : 0<U) (v : ℝ)
    (p : Fin (s+1) → F) (B : Finset (Fin s → F)) :
    let K := (pointJet U p).ker
    Module.finrank F (K ⧸ (realPointSpace γ n v p B).comap K.subtype) ≤
      B.card * (realHighIndices s γ n U v).card := by
  let K := (pointJet U p).ker
  let H := (conditions p B (realHighIndices s γ n U v)).comp K.subtype
  have eq : H.ker = (realPointSpace γ n v p B).comap K.subtype := by
    ext f
    have van := (pointJet_vanishes U hU p f.val).mp f.property
    change H f = 0 ↔ f.val ∈ realPointSpace γ n v p B
    rw [real_high_equations (γ:=γ) (n:=n) (v:=v) (B:=B) van]
    constructor
    · intro z b hb e he
      exact congrFun z (⟨b,hb⟩,⟨e,he⟩)
    · intro h
      funext e
      exact h e.1.val e.1.property e.2.val e.2.property
  change Module.finrank F (K ⧸ _) ≤ _
  rw [←eq,H.quotKerEquivRange.finrank_eq]
  exact (Submodule.finrank_le H.range).trans_eq (by simp)

end
end Spread
