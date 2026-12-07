import SmallVC.UpperGround
import SmallVC.UpperStability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace SmallVC
open Finset Filter
open scoped Classical
noncomputable section

theorem gap_binomial {n d : ℕ} (hd : 2≤d) (large : 2*(d+3)≤n) :
    (n:ℝ)^(d-1)/((2:ℝ)^(d-1)*(d-1).factorial) ≤ (n-3).choose (d-1) := by
  have h := pow_le_scaled_choose (k:=d-1) (m:=n-3) (t:=2) (n:=n) (by omega)
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm ((n-3).choose (d-1):ℝ)] using
    (Nat.cast_le (α:=ℝ)).mpr h

/-- Uniformly absorb the error in Theorem 1.4 into the binomial term
saved by removing two vertices. -/
theorem two_vertex_gap (d : ℕ) (hd : 2≤d) (A : ℝ) (ap : 0<A) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
      A*((n-2:ℕ):ℝ)^upperExponent d + c*(n:ℝ)^(d-1) ≤ (n-3).choose (d-1) := by
  let ε := 1/(4*(d:ℝ)-2)
  let B := (2:ℝ)^(d-1)*(d-1).factorial
  let c := 1/(2*B)
  have dr : (2:ℝ)≤d := by exact_mod_cast hd
  have den : 0<4*(d:ℝ)-2 := by linarith
  have ep : 0<ε := one_div_pos.mpr den
  have ep1 : ε≤1 := (div_le_one den).mpr (by linarith)
  have Bpos : 0<B := by dsimp [B]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have exp : 0 ≤ upperExponent d := by change 0 ≤ (d:ℝ)-1-ε; linarith
  have grows : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop ep).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,scale⟩ := eventually_atTop.mp (grows.eventually_ge_atTop (A/c))
  refine ⟨c,cp,max N (2*(d+3)),?_⟩
  intro n hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have save : A≤c*(n:ℝ)^ε := by
    have := (div_le_iff₀ cp).mp (scale n (by omega))
    linarith
  have down : ((n-2:ℕ):ℝ)^upperExponent d ≤ (n:ℝ)^upperExponent d :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le n 2) exp
  have identity : (n:ℝ)^ε*(n:ℝ)^upperExponent d = (n:ℝ)^(d-1) := by
    rw [←Real.rpow_add np,←Real.rpow_natCast, Nat.cast_sub (by omega : 1≤d), Nat.cast_one]
    congr 1
    change ε + ((d:ℝ)-1-ε) = _
    ring
  have cost : A*((n-2:ℕ):ℝ)^upperExponent d ≤ c*(n:ℝ)^(d-1) := by
    calc _ ≤ A*(n:ℝ)^upperExponent d := mul_le_mul_of_nonneg_left down ap.le
         _ ≤ (c*(n:ℝ)^ε)*(n:ℝ)^upperExponent d := mul_le_mul_of_nonneg_right save (by positivity)
         _ = _ := by rw [mul_assoc,identity]
  have gain : (n:ℝ)^(d-1)/B ≤ (n-3).choose (d-1) := gap_binomial hd (by omega)
  have twice : c*(n:ℝ)^(d-1)+c*(n:ℝ)^(d-1) = (n:ℝ)^(d-1)/B := by
    dsimp only [c]
    field_simp
    ring
  exact (add_le_add_left cost _).trans (twice.le.trans gain)

/-- All-or-none membership for two fixed vertices. On the remaining n−2
points use Theorem 1.4; the family containing both is bounded by the
number of all (d−1)-completions. -/
theorem two_vertices_stability (d : ℕ) (hd : 2≤d) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ {n : ℕ}, N≤n →
      ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) →
      (∀ A∈F, ∃ W, Missing F A W) →
      ∀ S : Finset (Fin n), S.card=2 → (∀ A∈F, Disjoint A S ∨ S⊆A) →
      (F.card:ℝ) ≤ (n-1).choose d - c*(n:ℝ)^(d-1) := by
  obtain ⟨A,ap,N₁,estimate⟩ := theorem1_4_on d hd
  obtain ⟨c,cp,N₂,gap⟩ := two_vertex_gap d hd A ap
  refine ⟨c,cp,max (N₁+3) N₂,?_⟩
  intro n hn F uni missing S sz dich
  let V := univ\S
  let G := F.filter (Disjoint · S)
  let H := F.filter (fun X => ¬Disjoint X S)
  have vs : V.card=n-2 := by simp [V,card_sdiff_of_subset,sz]
  have far : (G.card:ℝ) ≤ (n-3).choose d + A*((n-2:ℕ):ℝ)^upperExponent d := by
    have on (X) (h : X∈G) : X⊆V := fun x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (mem_filter.mp h).2 hx⟩
    have mis (X) (h : X∈G) : ∃ W, Missing G X W := by
      obtain ⟨W,m⟩ := missing X (mem_filter.mp h).1
      exact ⟨W,m.1,fun Z z => m.2 Z (mem_filter.mp z).1⟩
    have bound := estimate V (by omega) G on (fun X x => uni X (mem_filter.mp x).1) mis
    simpa only [vs,show n-2-1=n-3 by omega] using bound
  have near : H.card ≤ (n-2).choose (d-1) := by
    let U := ((univ : Finset (Fin n)).powersetCard (d+1)).filter (S⊆·)
    have sub : H⊆U := by
      intro X x
      obtain ⟨xf,nodis⟩ := mem_filter.mp x
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,uni X xf⟩,(dich X xf).resolve_left nodis⟩
    have := card_le_card sub
    simpa only [U,card_filter_powersetCard_subset _ _ _ (subset_univ S) (by omega : S.card≤d+1),
      sz,card_univ,Fintype.card_fin,show d+1-2=d-1 by omega] using this
  have all_ : G.card+H.card=F.card := card_filter_add_card_filter_not ..
  have pascal (a : ℕ) : (a+1).choose d=a.choose (d-1)+a.choose d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    exact Nat.choose_succ_succ ..
  have eq : (n-3).choose d+(n-2).choose (d-1)+(n-3).choose (d-1)=(n-1).choose d := by
    have h := pascal (n-3)
    have k := pascal (n-2)
    rw [show n-3+1=n-2 by omega] at h
    rw [show n-2+1=n-1 by omega] at k
    omega
  have ce := (Nat.cast_le (α:=ℝ)).mpr near
  have se := congrArg Nat.cast (α:=ℕ) (β:=ℝ) eq
  have fe := congrArg Nat.cast (α:=ℕ) (β:=ℝ) all_
  push_cast only [Nat.cast_add] at se fe
  linarith only [far,ce,se,fe,gap n (by omega)]

end
end SmallVC
