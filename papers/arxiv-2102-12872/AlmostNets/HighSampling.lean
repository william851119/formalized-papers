import AlmostNets.SampledNet
import AlmostNets.BlockSampling
import AlmostNets.PolySpace
import Mathlib.Algebra.Field.ZMod

namespace AlmostNets
open Finset Polynomial
open scoped Classical
noncomputable section

def centerEvent {G : Type*} [AddCommGroup G] (V K Y : Finset G) : Finset ↥V :=
  univ.filter (fun h ↦ h.val∈blockCenters K Y)

private theorem centerEvent_card {G : Type*} [AddCommGroup G] (V K Y : Finset G)
    (sub : blockCenters K Y⊆V) : (centerEvent V K Y).card=(blockCenters K Y).card := by
  let e : ↥(centerEvent V K Y) ≃ ↥(blockCenters K Y) := {
    toFun := fun h ↦ ⟨h.val.val,(mem_filter.mp h.property).2⟩
    invFun := fun h ↦ ⟨⟨h.val,sub h.property⟩,mem_filter.mpr ⟨mem_univ _,h.property⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- Claim 5 for polynomials. Exactly q^n of the q^(n+K) choices of h
hit the target, and every such intersection has exactly one element. -/
theorem claim_five {q n K : ℕ} [Fact q.Prime] (range : K≤n) (Y : Finset (Poly q))
    (inside : Y⊆boundedPolys q (n+K)) (card : Y.card=q^K)
    (affine : ∃ A D : Poly q, D≠0 ∧ n-K≤D.natDegree ∧ ∀ u∈Y,∃ g,u=A+g*D) :
    let L := boundedPolys q (n-K)
    let V := boundedPolys q (n+K)
    (∀ h : ↥V, (blockHits L Y h.val).card=if h∈centerEvent V L Y then 1 else 0) ∧
    (centerEvent V L Y).card=q^n ∧ (centerEvent V L Y).card*(q^K)=V.card := by
  dsimp only
  obtain ⟨A,D,nz,deg,form⟩ := affine
  have hits := block_centers_count (boundedPolys q (n-K)) Y
    (polynomial_blocks_separate A D nz deg _ _ (fun u hu ↦ mem_boundedPolys.mp hu) form)
  have sub : blockCenters (boundedPolys q (n-K)) Y⊆boundedPolys q (n+K) := by
    intro h hh
    obtain ⟨u,uy,a,al,rfl⟩ := (center_iff _ _ _).mp hh
    apply mem_boundedPolys.mpr
    apply (degree_sub_le _ _).trans_lt (max_lt (mem_boundedPolys.mp (inside uy)) _)
    exact (mem_boundedPolys.mp al).trans_le (by exact_mod_cast (by omega : n-K≤n+K))
  have amount : (centerEvent (boundedPolys q (n+K)) (boundedPolys q (n-K)) Y).card=q^n := by
    rw [centerEvent_card _ _ _ sub,hits.2,card,boundedPolys_card,←pow_add,Nat.add_sub_of_le range]
  refine ⟨?_,amount,by rw [amount,←pow_add,boundedPolys_card]⟩
  intro h
  by_cases c : h.val∈blockCenters (boundedPolys q (n-K)) Y <;> simpa [centerEvent,c] using hits.1 h.val

/-- A prescribed polynomial belongs to a uniform block with probability
q^(−2K). This is the individual-event count used in Claim 5. -/
theorem single_block_probability {q n K : ℕ} [Fact q.Prime] (range : K≤n) (u : Poly q)
    (hu : u∈boundedPolys q (n+K)) :
    let L := boundedPolys q (n-K)
    let V := boundedPolys q (n+K)
    (centerEvent V L {u}).card*q^(2*K)=V.card := by
  dsimp only
  have sub : blockCenters (boundedPolys q (n-K)) {u}⊆boundedPolys q (n+K) := by
    intro h hh
    obtain ⟨v,hv,a,ha,rfl⟩ := (center_iff _ _ _).mp hh
    have vu : v=u := mem_singleton.mp hv
    subst v
    exact mem_boundedPolys.mpr ((degree_sub_le _ _).trans_lt
      (max_lt (mem_boundedPolys.mp hu) ((mem_boundedPolys.mp ha).trans_le (by exact_mod_cast (by omega : n-K≤n+K)))))
  rw [centerEvent_card _ _ _ sub]
  simp only [blockCenters,Finset.singleton_biUnion,card_image_of_injective _ (fun _ _ e ↦ sub_right_injective e),
    boundedPolys_card,←pow_add]
  congr 1
  omega

/-- Sampling at n≥2K, with explicit polynomial inputs of Claims 1–4 and
the coarser exact-box count. The resulting configuration is a point set. -/
theorem high_level_sampling {q d n K m : ℕ} [Fact q.Prime] (hd : 0<d) (hK : 4≤K) (high : 2*K≤n)
    {ε : ℝ} (ep : 0<ε) (small : ε≤1/2) (mp : 0<m) (large : 33*(K:ℝ)*Real.log q≤m*ε^2)
    (C : Finset (Finset (Poly q))) (num : C.card≤q^(8*K))
    (target : ∀ Y∈C, Y⊆boundedPolys q (n+K) ∧ Y.card=q^K ∧
      ∃ A D : Poly q,D≠0 ∧ n-K≤D.natDegree ∧ ∀ u∈Y,∃ g,u=A+g*D)
    (r : Poly q → Point d) (cube : ∀ f,HalfOpenCube (r f))
    (fine : ∀ B : BasicBox q d, B.level=n → ∃ Y∈C, ∀ h∈boundedPolys q (n+K),
      markedCount B (fun u : ↥(boundedPolys q (n-K)) ↦ r (h+u.val))=(blockHits (boundedPolys q (n-K)) Y h).card)
    (coarse : ∀ B : BasicBox q d,B.level=n-2*K → ∀ h∈boundedPolys q (n+K),
      markedCount B (fun u : ↥(boundedPolys q (n-K)) ↦ r (h+u.val))=q^K) :
    ∃ P : Finset (Point d), IsAlmostNet q n m ε P ∧ IsAlmostNet q (n-2*K) (q^(2*K)*m:ℕ) 0 P := by
  let V := boundedPolys q (n+K)
  let L := boundedPolys q (n-K)
  have hq := (Fact.out : Nat.Prime q).two_le
  letI : Nonempty ↥V := ⟨⟨0,by simp [V]⟩⟩
  let A (i : ↥C) := centerEvent V L i.val
  have claim (i : ↥C) := claim_five (by omega : K≤n) i.val (target _ i.property).1
    (target _ i.property).2.1 (target _ i.property).2.2
  have rate i : (A i).card=q^n := (claim i).2.1
  have total : (q^K*m)*Fintype.card ↥L = q^n*m := by
    simp only [Fintype.card_coe,L,boundedPolys_card]
    rw [mul_right_comm,←pow_add,Nat.add_sub_of_le (by omega : K≤n)]
  have exactSize : q^n*m=q^(n-2*K)*(q^K*m*q^K) := by
    rw [mul_right_comm (q^K) m,←pow_add,←mul_assoc,←pow_add]
    congr 2
    omega
  have const : q^K*m*q^K=q^(2*K)*m := by rw [mul_right_comm,←pow_add, two_mul]
  rw [← const]
  apply net_from_blocks (X:=↥V) (J:=↥C) (U:=↥L) hd hq (Nat.sub_le ..) hK ep small mp large
    (by simpa using num) A _ (fun h u ↦ r (h.val+u.val)) (fun _ _ ↦ cube _) _ _ total exactSize
  · intro i
    rw [Fintype.card_coe,rate]
    simp only [V,boundedPolys_card,Nat.cast_pow,Nat.cast_mul,pow_add]
    have pos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
    field_simp
  · intro B hn
    obtain ⟨Y,hY,eq⟩ := fine B hn
    refine ⟨⟨Y,hY⟩,fun h ↦ (eq h.val h.property).trans ?_⟩
    by_cases c : h∈A ⟨Y,hY⟩
    · rw [if_pos c]
      exact ((claim ⟨Y,hY⟩).1 h).trans (if_pos c)
    · rw [if_neg c]
      exact ((claim ⟨Y,hY⟩).1 h).trans (if_neg c)
  · exact fun B hk h ↦ coarse B hk h.val h.property

end
end AlmostNets
