import Oddtown.UpperGram
import Oddtown.Cube

namespace Oddtown
open Finset Module Submodule
open scoped Classical
noncomputable section

/-- Lemma 3.1. The reduction of the totally orthogonal rows has rank at
most half the dimension left after accounting for the nonzero self-products. -/
theorem lemma3_1 {p a : ℕ} [Fact p.Prime] (ha : 0<a)
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (u : I→K→ℤ) (v : J→K→ℤ)
    (nonzero : ∀ i, reduce (p^a) (u i) ⬝ᵥ reduce (p^a) (u i)≠0)
    (uu : ∀ i j, i≠j → reduce (p^a) (u i) ⬝ᵥ reduce (p^a) (u j)=0)
    (vv : ∀ i j, reduce (p^a) (v i) ⬝ᵥ reduce (p^a) (v j)=0)
    (vu : ∀ i j, reduce (p^a) (v i) ⬝ᵥ reduce (p^a) (u j)=0) :
    Fintype.card I + 2*finrank (ZMod p) (span (ZMod p) (Set.range (fun j => reduce p (v j))))
      ≤ Fintype.card K := by
  obtain ⟨T,b,inj,same,ind⟩ := exists_linearIndependent' (ZMod p) (fun j => reduce p (v j))
  letI : Finite T := Finite.of_injective b inj
  letI : Fintype T := Fintype.ofFinite T
  rw [←same,finrank_span_eq_card ind]
  exact independent_gram_bound ha u (v ∘ b) nonzero uu (fun i j => vv (b i) (b j)) (fun i => vu (b i)) ind

variable {α : Type*} [DecidableEq α]

def active (F : Finset (Finset α)) (ℓ p : ℕ) :=
  F.filter fun A => ¬p^(ℓ.factorization p)∣A.card

def inactive (F : Finset (Finset α)) (ℓ p : ℕ) :=
  F.filter fun A => p^(ℓ.factorization p)∣A.card

omit [DecidableEq α] in
theorem active_add_inactive (F : Finset (Finset α)) (ℓ p : ℕ) :
    (active F ℓ p).card+(inactive F ℓ p).card=F.card := by
  rw [add_comm]
  exact card_filter_add_card_filter_not ..

theorem active_cover {ℓ : ℕ} {F : Finset (Finset α)} (pos : 0<ℓ) (odd : IsOddtown ℓ F) :
    F=ℓ.primeFactors.biUnion (active F ℓ) := by
  apply Subset.antisymm _ (biUnion_subset.mpr (fun _ _ => filter_subset ..))
  intro A ha
  by_contra no
  apply odd.1 A ha
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp divides
  by_cases h : k=0
  · simp [h]
  · have pℓ := (dvd_pow_self p h).trans divides
    have idx := Nat.mem_primeFactors.mpr ⟨hp,pℓ,pos.ne'⟩
    have factor : p^(ℓ.factorization p)∣A.card := by
      by_contra fail
      exact no (mem_biUnion.mpr ⟨p,idx,mem_filter.mpr ⟨ha,fail⟩⟩)
    exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization pos.ne').mp divides)).trans factor

theorem cover_bound {ℓ : ℕ} {F : Finset (Finset α)} (pos : 0<ℓ) (odd : IsOddtown ℓ F) :
    F.card ≤ ∑ p∈ℓ.primeFactors, (active F ℓ p).card := by
  calc _ = (ℓ.primeFactors.biUnion (active F ℓ)).card := congrArg card (active_cover pos odd)
       _ ≤ _ := card_biUnion_le

variable [Fintype α]

theorem indicator_dot (K : Type*) [CommSemiring K] (A B : Finset α) :
    indicator K A ⬝ᵥ indicator K B = ((A∩B).card : K) := by
  calc
    _ = ∑ x : α, if x∈A∩B then (1:K) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases ax : x∈A <;> by_cases bx : x∈B <;> simp [indicator,ax,bx]
    _ = _ := by
      rw [←sum_filter,show univ.filter (fun x => x∈A∩B)=A∩B by ext; simp]
      simp

omit [Fintype α] in
@[simp] theorem reduce_indicator (q : ℕ) (A : Finset α) :
    reduce q (indicator ℤ A)=indicator (ZMod q) A := by
  funext x
  by_cases hx : x∈A <;> simp [hx,reduce,indicator]

/-- Equation (13) for a single prime-power component of the modulus. -/
theorem component_rank_bound {ℓ p : ℕ} [Fact p.Prime] {F : Finset (Finset α)}
    (odd : IsOddtown ℓ F) (hp : p∈ℓ.primeFactors) :
    (active F ℓ p).card + 2*finrank (ZMod p)
      (span (ZMod p) (Set.range (fun A : inactive F ℓ p => indicator (ZMod p) A.val))) ≤ Fintype.card α := by
  let U := active F ℓ p
  let V := inactive F ℓ p
  let a := ℓ.factorization p
  have size : 0<a := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  have qdiv : p^a ∣ ℓ := Nat.ordProj_dvd ..
  have cross {A B : Finset α} (af : A∈F) (bf : B∈F) (ne : A≠B) :
      indicator (ZMod (p^a)) A ⬝ᵥ indicator (ZMod (p^a)) B=0 := by
    rw [indicator_dot,ZMod.natCast_eq_zero_iff]
    exact qdiv.trans (odd.2 A af B bf ne)
  have h := lemma3_1 (p:=p) size (fun A : U => indicator ℤ A.val) (fun A : V => indicator ℤ A.val)
  simp only [reduce_indicator,Fintype.card_coe] at h
  rw [show (fun A : V => reduce p (indicator ℤ A.val)) = (fun A : V => indicator (ZMod p) A.val) by
    funext A; exact reduce_indicator ..] at h
  apply h
  · intro A
    rw [indicator_dot,inter_self]
    exact fun eq => (mem_filter.mp A.property).2 ((ZMod.natCast_eq_zero_iff ..).mp eq)
  · exact fun A B ne => cross (mem_filter.mp A.property).1 (mem_filter.mp B.property).1 (fun eq => ne (Subtype.ext eq))
  · intro A B
    by_cases h : A=B
    · subst B
      rw [indicator_dot,inter_self,ZMod.natCast_eq_zero_iff]
      exact (mem_filter.mp A.property).2
    · exact cross (mem_filter.mp A.property).1 (mem_filter.mp B.property).1 (fun eq => h (Subtype.ext eq))
  · intro A B
    exact cross (mem_filter.mp A.property).1 (mem_filter.mp B.property).1
      (fun eq => (mem_filter.mp B.property).2 (eq ▸ (mem_filter.mp A.property).2))

theorem component_bound {ℓ p : ℕ} {F : Finset (Finset α)}
    (odd : IsOddtown ℓ F) (hp : p∈ℓ.primeFactors) : (active F ℓ p).card≤Fintype.card α := by
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have h := component_rank_bound odd hp
  omega

/-- The prime-power bound, summed over the distinct prime divisors of ℓ. -/
theorem trivial_bound {ℓ : ℕ} {F : Finset (Finset α)} (pos : 0<ℓ) (odd : IsOddtown ℓ F) :
    F.card ≤ ℓ.primeFactors.card * Fintype.card α := by
  apply (cover_bound pos odd).trans
  simpa using sum_le_sum (fun p hp => component_bound odd hp)

end
end Oddtown
