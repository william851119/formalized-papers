import SmallVC.InsideCounts

namespace SmallVC
open Finset

/-- Claim 3.9. A fiber over a (d−1)-face has at most |J|−1 members
unless that face is among the low-degree exceptions from Fact 3.6. -/
theorem claim3_9 {n d : ℕ} {F : Finset (Finset (Fin n))} (w : Finset (Fin n) → Finset (Fin n))
    (J : Finset (Fin n)) {K : ℝ} (hd : 0 < d) (large : 404*d ≤ n) (non : J.Nonempty)
    (small : 4*J.card ≤ n) (uniform : Uniform F (d+1))
    (missing : ∀ A∈F, Missing F A (w A))
    (density : ((((univ \ J).powersetCard d) \ outsideEdges F J).card : ℝ) ≤ K*n) :
    ((partFour F w J d ∪ partFive F w J d).card : ℝ) ≤
      (((J.card-1)*(n-J.card).choose (d-1):ℕ):ℝ) + 4*d*K := by
  classical
  let V := univ \ J
  let faces := V.powersetCard (d-1)
  let E := outsideEdges F J
  let S := lowDegree V E (d-1) (100*d+J.card)
  let T := partFour F w J d ∪ partFive F w J d
  let G (C : Finset (Fin n)) := coreGroup F w J d C
  have size : V.card=n-J.card := by simp [V,card_sdiff_of_subset]
  have maps : (T : Set _).MapsTo (fun A => w A \ J) faces := by
    intro A ha
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left J (subset_univ _),coreGroup_size uniform missing ha⟩
  have total : T.card = ∑ C∈faces, (G C).card := card_eq_sum_card_fiberwise maps
  have per {C} (c : C∈faces) : (G C).card ≤ (J.card-1) + if C∈S then 1 else 0 := by
    obtain ⟨cap,tight⟩ := coreGroup_bound (C:=C) hd non uniform missing
    change (G C).card ≤ J.card at cap
    have pos := card_pos.mpr non
    by_cases low : C∈S
    · simp only [if_pos low]
      omega
    · simp only [if_neg low,add_zero]
      have lt : (G C).card ≠ J.card := by
        intro eq
        exact low (mem_filter.mpr ⟨c,(tight eq).trans (Nat.le_add_left ..)⟩)
      omega
  have sumLow : (∑ C∈faces, if C∈S then 1 else 0) = S.card := by
    have sub : S ⊆ faces := filter_subset ..
    have eq : faces.filter (· ∈ S) = S := by
      ext C
      exact ⟨fun c => (mem_filter.mp c).2,fun c => mem_filter.mpr ⟨sub c,c⟩⟩
    rw [←sum_filter,eq]
    simp
  have cap : T.card ≤ (J.card-1)*(n-J.card).choose (d-1) + S.card := by
    rw [total]
    calc _ ≤ ∑ C∈faces, ((J.card-1) + if C∈S then 1 else 0) := sum_le_sum (fun C h => per h)
         _ = _ := by
           rw [sum_add_distrib,sumLow,sum_const,smul_eq_mul]
           simp [faces,size,Nat.mul_comm]
  have realCap := (Nat.cast_le (α:=ℝ)).mpr cap
  rw [Nat.cast_add] at realCap
  exact realCap.trans (add_le_add_right (fact3_6 hd large small size density) _)

end SmallVC
