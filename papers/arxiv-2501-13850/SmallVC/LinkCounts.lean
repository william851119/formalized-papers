import SmallVC.Links
import SmallVC.Sunflower
import SmallVC.SmallLayers
import Mathlib.Tactic.Ring

namespace SmallVC
open Finset
open scoped Classical FinsetFamily
noncomputable section
variable {n d : ℕ} {F : Finset (Finset (Fin n))} {B : Finset (Fin n) → Finset (Fin n)}

theorem global_short_count (hn : 1 ≤ n) {M : ℕ}
    (fib : ∀ W, (F.filter (fun A => B A=W)).card ≤ M) (k : ℕ) :
    (F.filter (fun A => (B A).card ≤ k)).card ≤ ((k+1)*n^k)*M := by
  let T := atMost (univ : Finset (Fin n)) k
  have h : F.filter (fun A => (B A).card ≤ k) ⊆ F.filter (fun A => B A ∈ T) := by
    intro A hA
    exact mem_filter.mpr ⟨(mem_filter.mp hA).1,mem_atMost (subset_univ _) (mem_filter.mp hA).2⟩
  have cap : T.card ≤ (k+1)*n^k := by
    simpa [T] using card_atMost (S := (univ : Finset (Fin n))) (by simpa using hn) k
  exact (card_le_card h).trans ((witness_count fib).trans (Nat.mul_le_mul_right M cap))

private theorem local_short_count (hn : 1 ≤ n) {M : ℕ}
    (fib : ∀ W, (F.filter (fun A => B A=W)).card ≤ M) (k : ℕ) (v : Fin n) :
    (F.filter (fun A => v ∈ B A ∧ (B A).card ≤ k+1)).card ≤ ((k+1)*n^k)*M := by
  let T := atMost (univ : Finset (Fin n)) k
  have h : F.filter (fun A => v ∈ B A ∧ (B A).card ≤ k+1) ⊆
      F.filter (fun A => B A ∈ T.image (insert v)) := by
    intro A hA
    obtain ⟨af,hv,sz⟩ := mem_filter.mp hA
    refine mem_filter.mpr ⟨af,mem_image.mpr ⟨(B A).erase v,?_,insert_erase hv⟩⟩
    exact mem_atMost (subset_univ _) (by rw [card_erase_of_mem hv]; omega)
  have cap : T.card ≤ (k+1)*n^k := by
    simpa [T] using card_atMost (S := (univ : Finset (Fin n))) (by simpa using hn) k
  exact (card_le_card h).trans ((witness_count fib).trans
    (Nat.mul_le_mul_right M (card_image_le.trans cap)))

/-- The two disjoint collections of (d−1)-faces off v fit in the ground layer. -/
private theorem shadow_plus_full (uniform : Uniform F (d+1))
    (missing : ∀ A ∈ F, Missing F A (B A)) (v : Fin n) :
    (∂ (linkY F B v)).card + (fullLinkWitness F B v d).card ≤ (n-1).choose (d-1) := by
  let U := (univ : Finset (Fin n)).erase v
  have sub : (∂ (linkY F B v)) ∪ fullLinkWitness F B v d ⊆ U.powersetCard (d-1) := by
    intro A ha
    rcases mem_union.mp ha with left|right
    · obtain ⟨X,hx,t,ht,rfl⟩ := mem_shadow_iff.mp left
      apply mem_powersetCard.mpr
      refine ⟨fun z hz => mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
      · intro eq
        exact linkY_avoids hx (eq ▸ mem_of_mem_erase hz)
      · rw [card_erase_of_mem ht,uniform_linkY uniform v X hx]
    · obtain ⟨X,hx,rfl⟩ := mem_image.mp right
      obtain ⟨_,hv,sz⟩ := mem_filter.mp hx
      exact mem_powersetCard.mpr ⟨erase_subset_erase v (subset_univ _),by rw [card_erase_of_mem hv,sz]⟩
  have h := card_le_card sub
  simpa only [card_union_of_disjoint (shadow_linkY_disjoint uniform missing v),card_powersetCard,U,
    card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin] using h

theorem shadow_plus_linkX (hn : 1 ≤ n) (hd : 2 ≤ d) (uniform : Uniform F (d+1))
    (missing : ∀ A ∈ F, Missing F A (B A)) {M : ℕ}
    (fib : ∀ W, (F.filter (fun A => B A=W)).card ≤ M) (v : Fin n) :
    (∂ (linkY F B v)).card + (linkX F B v).card ≤ (n-1).choose (d-1) + ((d-1)*n^(d-2))*M := by
  let H := F.filter (fun A => v ∈ B A ∧ (B A).card=d)
  let L := F.filter (fun A => v ∈ B A ∧ (B A).card ≤ (d-2)+1)
  have cover : F.filter (fun A => v ∈ B A) ⊆ H ∪ L := by
    intro A ha
    obtain ⟨af,hv⟩ := mem_filter.mp ha
    by_cases eq : (B A).card=d
    · exact mem_union_left _ (mem_filter.mpr ⟨af,hv,eq⟩)
    · have small := (missing A af).card_lt af
      rw [uniform A af] at small
      exact mem_union_right _ (mem_filter.mpr ⟨af,hv,by omega⟩)
  have high := shadow_plus_full uniform missing v
  rw [card_fullLinkWitness uniform missing v] at high
  change _ + H.card ≤ _ at high
  have low := local_short_count hn fib (d-2) v
  change L.card ≤ _ at low
  rw [show d-2+1=d-1 by omega] at low
  have all := (card_le_card cover).trans (card_union_le H L)
  rw [card_linkX (fun A ha => (missing A ha).1)]
  omega

theorem sum_linkX (inside : ∀ A ∈ F, B A ⊆ A) :
    ∑ v, (linkX F B v).card = ∑ A ∈ F, (B A).card := by
  calc
    _ = ∑ v : Fin n, ∑ A ∈ F, if v ∈ B A then 1 else 0 := by simp [card_linkX inside]
    _ = ∑ A ∈ F, ∑ v : Fin n, if v ∈ B A then 1 else 0 := sum_comm
    _ = _ := by simp

theorem card_le_sum_linkY (missing : ∀ A ∈ F, Missing F A (B A)) :
    F.card ≤ ∑ v, (linkY F B v).card := by
  have h : ∑ v, (linkY F B v).card = ∑ A ∈ F, (A \ B A).card := by
    calc
      _ = ∑ v : Fin n, ∑ A ∈ F, if v ∈ A \ B A then 1 else 0 := by simp [card_linkY]
      _ = ∑ A ∈ F, ∑ v : Fin n, if v ∈ A \ B A then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro A _
        generalize A \ B A = D
        simp
  rw [h]
  calc
    F.card = ∑ _ ∈ F, 1 := by simp
    _ ≤ _ := sum_le_sum fun A ha => by
      have lt := (missing A ha).card_lt ha
      rw [card_sdiff_of_subset (missing A ha).1]
      omega

theorem sum_link_deficit (hn : 1 ≤ n) (hd : 2 ≤ d) (uniform : Uniform F (d+1))
    (missing : ∀ A ∈ F, Missing F A (B A)) {M : ℕ}
    (fib : ∀ W, (F.filter (fun A => B A=W)).card ≤ M)
    (cap : ∀ v, (linkX F B v).card ≤ (n-1).choose (d-1))
    (dense : (n-1).choose d ≤ F.card) :
    ∑ v, ((n-1).choose (d-1) - (linkX F B v).card) ≤
      (d+d*d*M)*n^(d-1) := by
  let K := (n-1).choose (d-1)
  let L := F.filter (fun A => (B A).card ≤ d-1)
  have short := global_short_count hn fib (d-1)
  change L.card ≤ _ at short
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at short
  have mass : d*F.card ≤ (∑ v, (linkX F B v).card) + d*L.card := by
    rw [sum_linkX (fun A ha => (missing A ha).1)]
    calc
      d*F.card = ∑ _ ∈ F, d := by simp [Nat.mul_comm]
      _ ≤ ∑ A ∈ F, ((B A).card + if (B A).card ≤ d-1 then d else 0) := by
        apply sum_le_sum
        intro A ha
        split <;> omega
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [L,Nat.mul_comm]
  have deficit : (∑ v, (K-(linkX F B v).card)) + (∑ v, (linkX F B v).card) = n*K := by
    rw [← sum_add_distrib]
    simp [Nat.sub_add_cancel (cap _),K]
  have choose := Nat.add_one_mul_choose_eq (n-1) (d-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel (by omega : 1 ≤ d)] at choose
  have pascal : n.choose d = (n-1).choose d + K := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp [K,Nat.choose_succ_succ,Nat.add_comm]
  rw [pascal,Nat.add_mul] at choose
  change n*K = _ at choose
  have kl : K ≤ n^(d-1) :=
    (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _)
  have densen := Nat.mul_le_mul_left d dense
  have sCap := Nat.mul_le_mul_left d short
  have kCap := Nat.mul_le_mul_right d kl
  change ∑ v, (K-(linkX F B v).card) ≤ _
  calc
    _ ≤ K*d+d*L.card := by rw [Nat.mul_comm d ((n-1).choose d)] at densen; omega
    _ ≤ n^(d-1)*d + d*(d*n^(d-1)*M) := Nat.add_le_add kCap sCap
    _ = _ := by ring

end
end SmallVC
