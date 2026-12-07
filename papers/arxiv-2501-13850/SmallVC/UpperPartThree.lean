import SmallVC.UpperCoreCount
import SmallVC.UpperFibers
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SmallVC
open Finset
open scoped Classical
noncomputable section

private def commonWitness {n : ℕ} (F : Finset (Finset (Fin n))) (w : Finset (Fin n) → Finset (Fin n))
    (J D : Finset (Fin n)) (d : ℕ) : Prop :=
  ∃ c : Collision F w J D d, w (insert c.left D)=w (insert c.right D)

private theorem equal_witness_count {n d : ℕ} {F : Finset (Finset (Fin n))}
    {w : Finset (Fin n) → Finset (Fin n)} {J : Finset (Fin n)} (hd : 2≤d)
    (uniform : Uniform F (d+1)) (wit : ∀ A∈F, Missing F A (w A)) :
    ((repeatedEdges F w J d).filter (fun D => commonWitness F w J D d)).card ≤
      (lowDegree (univ\J) (outsideEdges F J) (d-1) (100*d+J.card)).card := by
  classical
  let L := (repeatedEdges F w J d).filter (fun D => commonWitness F w J D d)
  let S := lowDegree (univ\J) (outsideEdges F J) (d-1) (100*d+J.card)
  have pick (D) (h : D∈L) : ∃ W∈S, W⊆D ∧ ∀ A∈outsideEdges F J, W⊆A → A=D := by
    obtain ⟨rep,c,same⟩ := mem_filter.mp h
    let W := w (insert c.left D)
    have unique (E) (edge : E∈outsideEdges F J) (sub : W⊆E) := c.same_unique wit same uniform edge sub
    have cap : (outsideEdges F J).filter (W⊆·) ⊆ {D} :=
      fun A ha => mem_singleton.mpr (unique A (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    have size := card_le_card cap
    rw [card_singleton] at size
    have sub := (mem_powersetCard.mp (mem_filter.mp rep).1).1
    have cs := c.first_card
    refine ⟨W,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨c.first_sub.trans sub,by dsimp [W]; omega⟩,by omega⟩,
      c.first_sub,unique⟩
  let face (D) := if h : D∈L then (pick D h).choose else ∅
  have spec {D} (h : D∈L) : face D∈S ∧ face D⊆D ∧
      ∀ A∈outsideEdges F J, face D⊆A → A=D := by simpa [face,h] using (pick D h).choose_spec
  apply card_le_card_of_injOn face (fun D h => (spec h).1)
  intro A hA B hB eq
  obtain ⟨c,_⟩ := (mem_filter.mp hA).2
  exact (spec hB).2.2 A c.edge_mem (eq ▸ (spec hA).2.1)

private theorem unequal_witness_count {n d : ℕ} {K : ℝ} {F : Finset (Finset (Fin n))}
    {w : Finset (Fin n) → Finset (Fin n)} {J : Finset (Fin n)} (hd : 2≤d) (k0 : 0≤K)
    (uniform : Uniform F (d+1)) (wit : ∀ A∈F, Missing F A (w A))
    (density : ((((univ\J).powersetCard d) \ outsideEdges F J).card:ℝ) ≤ K*n) :
    (((repeatedEdges F w J d).filter (fun D => ¬commonWitness F w J D d)).card : ℝ) ≤
      (2^(d+1):ℝ)*Real.sqrt (K*(n:ℝ)^(d-1))+(n:ℝ)^(d-2) := by
  classical
  let V := univ\J
  let H := (repeatedEdges F w J d).filter (fun D => ¬commonWitness F w J D d)
  let Kt := V.powersetCard (d-2)
  have sub {D} (h : D∈H) : D⊆V := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have pick (D) (h : D∈H) : ∃ C, Nonempty (CorePair F w J D C d) := by
    obtain ⟨rep,equal⟩ := mem_filter.mp h
    obtain ⟨c⟩ := repeated_collision hd uniform wit rep
    exact c.corePair (fun eq => equal ⟨c,eq⟩)
  let core (D) := if h : D∈H then (pick D h).choose else ∅
  have cert {D} (h : D∈H) : Nonempty (CorePair F w J D (core D) d) := by
    simpa only [core,dif_pos h] using (pick D h).choose_spec
  let family (C) := H.filter (fun D => core D=C)
  let value (C) := (family C).card
  have eq : H.card = ∑ C∈Kt, value C := by
    apply card_eq_sum_card_fiberwise
    intro D h
    obtain ⟨p⟩ := cert h
    have sz := p.size
    exact mem_powersetCard.mpr ⟨p.sub.trans (sub h),by omega⟩
  have pairs {C} (_h : C∈Kt) :
      (value C).choose 2 ≤ (((V.powersetCard d \ outsideEdges F J).filter (C ⊆ ·))).card := by
    apply core_pairs_bound wit
    · intro D h
      obtain ⟨member,equal⟩ := mem_filter.mp h
      exact equal ▸ cert member
    · exact fun D h => sub (mem_filter.mp h).1
  have sum := core_sum_choose value (fun _ h => pairs h)
  have size : Kt.card ≤ n^(d-2) := by
    rw [show Kt.card=V.card.choose (d-2) from card_powersetCard ..]
    have cap : V.card≤n := by simpa using card_le_univ V
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left cap _)
  change (H.card:ℝ) ≤ _
  rw [eq]
  apply sum_core_sizes value hd k0 size
  have realSum := (Nat.cast_le (α:=ℝ)).mpr sum
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at realSum
  exact realSum.trans ((mul_le_mul_of_nonneg_right density (show 0≤(2:ℝ)^d by positivity)).trans_eq (mul_comm ..))

/-- Claim 3.8. The excess multiplicity of the map from the second and
third subfamilies is controlled by low-degree faces and pairs of missing
edges counted over (d−2)-cores. -/
theorem claim3_8 {n d : ℕ} {K : ℝ} (hd : 2≤d) (large : 404*d≤n)
    {F : Finset (Finset (Fin n))} {w : Finset (Fin n) → Finset (Fin n)} {J : Finset (Fin n)}
    (small : 4*J.card≤n) (uniform : Uniform F (d+1)) (largest : ∀ A∈F, LargestMissing F A (w A))
    (k0 : 0≤K) (density : ((((univ\J).powersetCard d) \ outsideEdges F J).card:ℝ) ≤ K*n) :
    ((partTwo F w J d ∪ partThree F w J d).card:ℝ) ≤ (n-J.card).choose d +
      ((d:ℝ) * ((((d+3)*(d+1)+1)^(d+1):ℕ):ℝ) * (4*d+2^(d+1)+1)) *
        (K + Real.sqrt (K*(n:ℝ)^((d:ℝ)-1)) + (n:ℝ)^((d:ℝ)-2)) := by
  classical
  let V := univ\J
  let L := repeatedEdges F w J d
  let p := fun D => commonWitness F w J D d
  let M := ((d+3)*(d+1)+1)^(d+1)
  have wit (A) (h : A∈F) := (largest A h).1
  have sz : V.card=n-J.card := by simp [V,card_sdiff_of_subset (subset_univ J)]
  have a := (Nat.cast_le (α:=ℝ)).mpr (equal_witness_count (J:=J) hd uniform wit)
  have b := a.trans (fact3_6 (by omega) large small sz density)
  have c := unequal_witness_count hd k0 uniform wit density
  have split := card_filter_add_card_filter_not (s:=L) p
  have total : (L.card:ℝ) ≤ 4*d*K + ((2^(d+1):ℝ)*Real.sqrt (K*(n:ℝ)^(d-1))+(n:ℝ)^(d-2)) := by
    rw [←split,Nat.cast_add]
    exact add_le_add b c
  have step := (Nat.cast_le (α:=ℝ)).mpr (count_part_fibers (J:=J) hd uniform wit (claim3_2 uniform largest))
  change _ ≤ ((V.card.choose d+L.card*(d*M):ℕ):ℝ) at step
  rw [sz,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at step
  have nonnegative : 0≤(d:ℝ)*M := by positivity
  have ex (k : ℕ) (h : k≤d) : (n:ℝ)^((d:ℝ)-k)=(n:ℝ)^(d-k) := by
    rw [←Real.rpow_natCast,Nat.cast_sub h]
  rw [show (1:ℝ)=(1:ℕ) by norm_num,ex 1 (by omega),show (2:ℝ)=(2:ℕ) by norm_num,ex 2 hd]
  simp only [Nat.cast_ofNat,Nat.cast_one]
  let z := Real.sqrt (K*(n:ℝ)^(d-1))
  let y := (n:ℝ)^(d-2)
  have rz : 0≤z := Real.sqrt_nonneg _
  have ry : 0≤y := by dsimp [y]; positivity
  have combined : 4*(d:ℝ)*K + ((2^(d+1):ℝ)*z+y) ≤
      (4*d+2^(d+1)+1)*(K+z+y) := by
    nlinarith only [k0,rz,ry,mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) rz,
      mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) ry,
      mul_nonneg (show (0:ℝ)≤2^(d+1) by positivity) k0,mul_nonneg (show (0:ℝ)≤2^(d+1) by positivity) ry]
  apply step.trans
  apply add_le_add_right
  calc (L.card:ℝ)*((d:ℝ)*M) ≤ ((4*d+2^(d+1)+1)*(K+z+y))*((d:ℝ)*M) :=
          mul_le_mul_of_nonneg_right (total.trans combined) nonnegative
       _ = _ := by change _ = ((d:ℝ)*M*(4*d+2^(d+1)+1))*(K+z+y); ring

end
end SmallVC
