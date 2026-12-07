import AlmostNets.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [AddCommGroup G]

/-- Low-degree polynomials K, the truncated polynomial set Y, and sampled
block h+K. Membership counts retain multiplicities over independent draws. -/
def blockHits (K Y : Finset G) (h : G) := Y.filter (fun u ↦ u-h∈K)

def blockCenters (K Y : Finset G) := Y.biUnion (fun u ↦ K.image (fun z ↦ u-z))

theorem center_iff (K Y : Finset G) (h : G) : h∈blockCenters K Y ↔ ∃ u∈Y,∃ a∈K,u-a=h := by
  simp only [blockCenters,mem_biUnion,mem_image]

theorem mem_blockCenters (K Y : Finset G) (h : G) :
    h∈blockCenters K Y ↔ (blockHits K Y h).Nonempty := by
  constructor
  · intro mem
    obtain ⟨u,hu,hc⟩ := mem_biUnion.mp mem
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    exact ⟨u,mem_filter.mpr ⟨hu,by simpa using hk⟩⟩
  · rintro ⟨u,hu⟩
    obtain ⟨hy,hk⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨u,hy,mem_image.mpr ⟨u-h,hk,by abel⟩⟩

/-- The disjoint cosets in Claim 5. -/
theorem block_centers_count (K Y : Finset G)
    (separate : ∀ u∈Y,∀ v∈Y,∀ a∈K,∀ b∈K,u-a=v-b → u=v) :
    (∀ h, (blockHits K Y h).card = if h∈blockCenters K Y then 1 else 0) ∧
    (blockCenters K Y).card = Y.card*K.card := by
  constructor
  · intro h
    by_cases c : h∈blockCenters K Y
    · rw [if_pos c]
      have upper : (blockHits K Y h).card≤1 := card_le_one.mpr (by
        intro u hu v hv
        obtain ⟨uy,uk⟩ := mem_filter.mp hu
        obtain ⟨vy,vk⟩ := mem_filter.mp hv
        exact separate u uy v vy (u-h) uk (v-h) vk (by abel))
      have lower := card_pos.mpr ((mem_blockCenters K Y h).mp c)
      omega
    · rw [if_neg c]
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun ne ↦ c ((mem_blockCenters K Y h).mpr ne)))
  · rw [blockCenters,card_biUnion]
    · simp [card_image_of_injective _ (fun _ _ e ↦ sub_right_injective e)]
    · intro u hu v hv neq
      apply disjoint_left.mpr
      intro z zu zv
      obtain ⟨a,ha,ea⟩ := mem_image.mp zu
      obtain ⟨b,hb,eb⟩ := mem_image.mp zv
      exact neq (separate _ hu _ hv _ ha _ hb (ea.trans eb.symm))

/-- Distinct polynomials in A+D·F[x] cannot share a block of degrees below k
when the degree of nonzero D is at least k. -/
theorem polynomial_blocks_separate {F : Type*} [Field F] (A D : Polynomial F) {k : ℕ}
    (nonzero : D≠0) (high : k≤D.natDegree) (K Y : Finset (Polynomial F))
    (low : ∀ x∈K,x.degree<k) (form : ∀ u∈Y,∃ g,u=A+g*D) :
    ∀ u∈Y,∀ v∈Y,∀ a∈K,∀ b∈K,u-a=v-b → u=v := by
  intro u hu v hv a ha b hb eq
  obtain ⟨g,rfl⟩ := form u hu
  obtain ⟨g',rfl⟩ := form v hv
  by_contra ne
  have ng : g-g'≠0 := sub_ne_zero.mpr fun h ↦ ne (by rw [h])
  have key : (g-g')*D=a-b := by linear_combination eq
  have deg := (Polynomial.degree_sub_le a b).trans_lt (max_lt (low a ha) (low b hb))
  rw [←key,Polynomial.degree_eq_natDegree (mul_ne_zero ng nonzero),Polynomial.natDegree_mul ng nonzero] at deg
  have h : (g-g').natDegree+D.natDegree<k := WithBot.coe_lt_coe.mp deg
  omega

end
end AlmostNets
