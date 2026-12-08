import BrownErdosSos.PackingThinMean

namespace BrownErdosSos.Packing.Thin
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

/-- Delete exactly the excess at an overfull resource. -/
def trim (R T : Finset X) (D : ℕ) : Finset X :=
  (exists_subset_card_eq (s:=R∩T) (Nat.sub_le (R∩T).card D)).choose

theorem trim_spec (R T : Finset X) (D : ℕ) : trim R T D⊆R∩T ∧ (trim R T D).card=(R∩T).card-D :=
  (exists_subset_card_eq (s:=R∩T) (Nat.sub_le (R∩T).card D)).choose_spec

theorem trimmed_capacity (R T A : Finset X) (D : ℕ) (sub : A⊆T)
    (avoid : Disjoint A (trim R T D)) : (R∩A).card≤D := by
  have inc : R∩A⊆(R∩T)\trim R T D := by
    intro x hx
    obtain ⟨xr,xa⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨xr,sub xa⟩,disjoint_left.mp avoid xa⟩
  have le := card_le_card inc
  rw [card_sdiff_of_subset (trim_spec R T D).1,(trim_spec R T D).2] at le
  omega

theorem trim_cost (E R : Finset X) (sub : R⊆E) {q a : ℝ} (lo : 0≤q) (hi : q≤1)
    (apos : 0<a) (D : ℕ) (gap : R.card*q+a≤D) :
    mean E q (fun T=>((trim R T D).card:ℝ))≤(R.card*q)/a := by
  have point (T : Finset X) : a*((trim R T D).card:ℝ)≤(((R∩T).card:ℝ)-R.card*q)^2 := by
    rw [(trim_spec ..).2]
    by_cases low : (R∩T).card≤D
    · rw [Nat.sub_eq_zero_of_le low,Nat.cast_zero,mul_zero]; positivity
    · have small : (D:ℝ)≤(R∩T).card := by exact_mod_cast (by omega : D≤(R∩T).card)
      rw [Nat.cast_sub (by omega)]
      have u : a≤((R∩T).card:ℝ)-R.card*q := by linarith
      have v : (R∩T).card-(D:ℝ)≤(R∩T).card-R.card*q := by linarith
      exact (mul_le_mul u v (by linarith) (by linarith)).trans_eq (sq ..).symm
  have avg := mean_mono E lo hi (fun T _=>point T)
  rw [mean_scale,variance E q R sub] at avg
  apply (le_div_iff₀ apos).mpr
  have nonneg : 0≤R.card*q := mul_nonneg (by positivity) lo
  linarith [mul_nonneg nonneg lo]

def live (F : Finset (Finset X)) (T : Finset X) := F.filter fun B=>B⊆T
def localDegree (F : Finset (Finset X)) (T : Finset X) (x : X) :=
  ((live F T).filter fun B=>x∈B).card
def heavy (F : Finset (Finset X)) (T : Finset X) (cap : ℕ) := T.filter fun x=>cap<localDegree F T x

theorem localDegree_mono (F : Finset (Finset X)) {A T : Finset X} (sub : A⊆T) (x : X) :
    localDegree F A x≤localDegree F T x := by
  apply card_le_card
  intro B h
  obtain ⟨liveA,mem⟩ := mem_filter.mp h
  obtain ⟨bF,ba⟩ := mem_filter.mp liveA
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨bF,ba.trans sub⟩,mem⟩

theorem heavy_arity (F : Finset (Finset X)) (T : Finset X) (cap j : ℕ)
    (uniform : ∀B∈F,B.card=j) :
    (heavy F T cap).card*cap≤(live F T).card*j := by
  calc
    _ = ∑ _x∈heavy F T cap,cap := by simp
    _ ≤ ∑ x∈heavy F T cap,localDegree F T x := sum_le_sum fun x h=>(mem_filter.mp h).2.le
    _ ≤ ∑ x∈T,localDegree F T x := sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ B∈live F T,∑x∈T,if x∈B then 1 else 0 := by
      unfold localDegree
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [←sum_filter]
      simp
    _ = _ := sum_const_nat (fun B hb=>by
      have sub := (mem_filter.mp hb).2
      rw [←sum_filter]
      have eq : T.filter (·∈B)=B := by ext x; simpa [mem_filter] using (fun h=>sub h : x∈B→x∈T)
      simp [eq,uniform B (mem_filter.mp hb).1])

theorem heavy_cost (E : Finset X) (F : Finset (Finset X)) {q : ℝ} (lo : 0≤q) (hi : q≤1)
    (cap j : ℕ) (pos : 0<cap) (sub : ∀B∈F,B⊆E) (uniform : ∀B∈F,B.card=j) :
    mean E q (fun T=>((heavy F T cap).card:ℝ)) ≤ j*(F.card:ℝ)*q^j/cap := by
  have point (T : Finset X) : (cap:ℝ)*(heavy F T cap).card≤j*((live F T).card:ℝ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using heavy_arity F T cap j uniform :
      cap*(heavy F T cap).card≤j*(live F T).card)
  have avg := mean_mono E lo hi fun T _=>point T
  rw [mean_scale,mean_scale,show mean E q (fun T=>((live F T).card:ℝ))=F.card*q^j from
    expected_occurrences E q F sub j uniform] at avg
  apply (le_div_iff₀ (by exact_mod_cast pos)).mpr
  linarith only [avg]

def banned (F : Finset (Finset X)) (T : Finset X) := (live F T).biUnion id

theorem banned_cost (E : Finset X) (F : Finset (Finset X)) {q : ℝ} (lo : 0≤q) (hi : q≤1)
    (j : ℕ) (sub : ∀B∈F,B⊆E) (uniform : ∀B∈F,B.card=j) :
    mean E q (fun T=>((banned F T).card:ℝ))≤j*F.card*q^j := by
  have point (T : Finset X) : ((banned F T).card:ℝ)≤j*((live F T).card:ℝ) := by
    have le : (banned F T).card≤(live F T).card*j :=
      (card_biUnion_le (s:=live F T) (t:=id)).trans_eq (sum_const_nat (fun B hb=>uniform B (mem_filter.mp hb).1))
    exact_mod_cast (by simpa [Nat.mul_comm] using le : (banned F T).card≤j*(live F T).card)
  have avg := mean_mono E lo hi fun T _=>point T
  rw [mean_scale,show mean E q (fun T=>((live F T).card:ℝ))=F.card*q^j from
    expected_occurrences E q F sub j uniform] at avg
  simpa [mul_assoc] using avg

end
end BrownErdosSos.Packing.Thin
