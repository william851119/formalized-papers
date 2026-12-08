import KKEntropy.FlatCountsComponents

namespace KKEntropy.Questions.FlatCounts
open Finset Function Module
open scoped Classical
noncomputable section

/-- For a nonempty configuration, the total number of mixed Taylor
functionals spans the ambient polynomial space of each degree. -/
def Spanning (r : ℕ) (D : Fin 3 → ℕ) : Prop :=
  ∀ (P L : Type) [Fintype P] [Nonempty P] [Fintype L] [DecidableEq P] [DecidableEq L]
    (C : ThreeFlatConfiguration P L r) (dim : L→ℕ),
    (∀ l,finrank ℝ (C.flat l).direction=dim l) →
    (∀ p i,dim (C.pick p i)=D i) →
    (∀ p,Injective (C.pick p)) ∧
    ∃ x : ∀ l,sites C.pick l→Fin (dim l)→ℝ, (∀l,Injective (x l)) ∧
      ∃ tag : P→ℕ, Injective tag ∧ ∀ (n : ℕ) (a : P→ℤ),
        (n+r).choose r ≤ ∑p,Balance.mass (counts C.pick dim x tag n) a p

def restrictPoints {P L : Type} {r : ℕ} (C : ThreeFlatConfiguration P L r)
    (S : Finset P) : ThreeFlatConfiguration S L r where
  point p := C.point p.val
  distinct := C.distinct.comp Subtype.val_injective
  flat := C.flat
  pick := restrictedPick C.pick S
  incident p := C.incident p.val
  transverse p := C.transverse p.val

private theorem allocate {P L : Type} [Fintype P] [Nonempty P] [Fintype L] {r : ℕ}
    (C : ThreeFlatConfiguration P L r) (D : Fin 3→ℕ) (dim : L→ℕ) (span : Spanning r D)
    (rank : ∀l,finrank ℝ (C.flat l).direction=dim l) (dims : ∀p i,dim (C.pick p i)=D i)
    (total : D 0+D 1+D 2=r) (conn : Connected C.pick) :
    ∃ b : P→Fin 3→ℝ, (∀p i,0≤b p i) ∧ Fits C.pick b ∧
      ∀p, ((∏i,(D i).factorial:ℕ):ℝ)/(r.factorial:ℝ)≤(Fintype.card P:ℝ)*∏i,b p i := by
  obtain ⟨distinct,x,inj,tag,label,global⟩ := span P L C dim rank dims
  exact exists_normalized C.pick dim x tag distinct conn inj label D dims r total global

private theorem group_capacity {P L : Type} [Fintype P] [DecidableEq L] (pick : P→Fin 3→L)
    {b : P→Fin 3→ℝ} (fits : Fits pick b) (G : Finset L) (sel : Finset (Fin 3))
    (matchGroup : ∀p i,pick p i∈G ↔ i∈sel) :
    (∑p,∑i∈sel,b p i) ≤ (used pick univ∩G).card := by
  have membership (p i) : pick p i∈used pick univ∩G ↔ i∈sel := by
    have active : pick p i∈used pick univ := (mem_used pick).mpr ⟨p,mem_univ _,i,rfl⟩
    simp only [mem_inter,active,true_and,matchGroup]
  simpa only [membership,sum_ite_mem,univ_inter] using fits (used pick univ∩G)

/-- The three-plane specialization of the flat-joints estimate, including
disconnected configurations and unused flats. -/
theorem three_planes_of_spanning (span : Spanning 6 (fun _ => 2)) : ThreePlanesEstimate := by
  intro P L _ _ C rank
  let U := (univ : Finset L)
  have localBound (S : Finset P) (conn : Connected (restrictedPick C.pick S)) :
      (S.card:ℝ)^2 ≤ (10/3:ℝ)*((used C.pick S∩U).card:ℝ)*((used C.pick S∩U).card:ℝ)^2 := by
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp [used]
    letI : Nonempty S := ne.to_subtype
    let B := restrictPoints C S
    obtain ⟨b,nn,fits,joint⟩ := allocate B _ (fun _ => 2) span rank (fun _ _ => rfl) rfl conn
    have budget := group_capacity B.pick fits U univ (fun _ _ => by simp [U])
    change _ ≤ ((used (restrictedPick C.pick S) univ∩U).card:ℝ) at budget
    rw [used_on,sum_comm] at budget
    have bound := three_plane_totals b nn (N:=(used C.pick S∩U).card) (fun p => by
      have row := joint p
      norm_num [Fin.prod_univ_three,Nat.factorial] at row
      simp only [Fintype.card_coe,Fin.prod_univ_three]
      linarith only [row]) budget
    simp only [Fintype.card_coe] at bound
    linarith only [bound]
  have bound := of_connected C.pick U U (by norm_num : (0:ℝ)≤10/3) localBound univ
  have size : (((used C.pick univ∩U).card):ℝ)≤(Fintype.card L:ℝ) :=
    Nat.cast_le.mpr (card_le_univ _)
  simp only [card_univ] at bound
  norm_num [Nat.factorial]
  calc (Fintype.card P:ℝ)^2 ≤ (10/3:ℝ)*((used C.pick univ∩U).card:ℝ)^3 := by linarith only [bound]
       _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
/-- The plane and two-line specialization. The first position consumes
the plane capacity and the other two consume a common line capacity. -/
theorem mixed_of_spanning (span : Spanning 4 ![2,1,1]) : TwoLinesPlaneEstimate := by
  intro P L₂ L₁ _ _ _ C color plane line
  let G := univ.image (Sum.inl : L₂→L₂⊕L₁)
  let H := univ.image (Sum.inr : L₁→L₂⊕L₁)
  let dim : L₂⊕L₁ → ℕ := Sum.elim (fun _=>2) (fun _=>1)
  have left (l : L₂⊕L₁) : l∈G ↔ l.isLeft := by cases l <;> simp [G]
  have right (l : L₂⊕L₁) : l∈H ↔ l.isRight := by cases l <;> simp [H]
  have ldim {l : L₂⊕L₁} : l.isLeft → dim l=2 := by cases l <;> simp [dim]
  have rdim {l : L₂⊕L₁} : l.isRight → dim l=1 := by cases l <;> simp [dim]
  have exclusive {l : L₂⊕L₁} : l.isRight ↔ ¬l.isLeft := by cases l <;> simp
  have rank (l : L₂⊕L₁) : finrank ℝ (C.flat l).direction=dim l := by cases l with | inl a => exact plane a | inr a => exact line a
  have dims (p i) : dim (C.pick p i)=![2,1,1] i := by
    fin_cases i
    · exact ldim (color p).1
    · exact rdim (color p).2.1
    · exact rdim (color p).2.2
  have localBound (S : Finset P) (conn : Connected (restrictedPick C.pick S)) :
      (S.card:ℝ)^2 ≤ 3*((used C.pick S∩G).card:ℝ)*((used C.pick S∩H).card:ℝ)^2 := by
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp [used]
    letI : Nonempty S := ne.to_subtype
    let B := restrictPoints C S
    obtain ⟨b,nn,fits,joint⟩ := allocate B _ dim span rank (fun p => dims p.val) rfl conn
    have planeBudget := group_capacity B.pick fits G {0} (fun p i => by
      rw [left]
      fin_cases i
      · simpa [B,restrictPoints,restrictedPick] using (color p.val).1
      · simpa [B,restrictPoints,restrictedPick] using exclusive.mp (color p.val).2.1
      · simpa [B,restrictPoints,restrictedPick] using exclusive.mp (color p.val).2.2)
    have lineBudget := group_capacity B.pick fits H {1,2} (fun p i => by
      rw [right]
      fin_cases i
      · simpa [B,restrictPoints,restrictedPick] using (fun h => exclusive.mp h (color p.val).1 : ¬(C.pick p.val 0).isRight)
      · simpa [B,restrictPoints,restrictedPick] using (color p.val).2.1
      · simpa [B,restrictPoints,restrictedPick] using (color p.val).2.2)
    change _≤((used (restrictedPick C.pick S) univ∩G).card:ℝ) at planeBudget
    change _≤((used (restrictedPick C.pick S) univ∩H).card:ℝ) at lineBudget
    rw [used_on] at planeBudget lineBudget
    simp [sum_add_distrib] at planeBudget lineBudget
    have bound := mixed_totals b nn (N₂:=(used C.pick S∩G).card) (N₃:=(used C.pick S∩H).card) (fun p => by
      have row := joint p
      have last : (![2,1,1] 2:ℕ)=1 := rfl
      norm_num [Fin.prod_univ_three,Nat.factorial,last] at row
      simp only [Fintype.card_coe,Fin.prod_univ_three]
      linarith only [row]) planeBudget lineBudget
    simpa only [Fintype.card_coe] using bound
  have bound := of_connected C.pick G H (by norm_num : (0:ℝ)≤3) localBound univ
  have gsize : (used C.pick univ∩G).card ≤ Fintype.card L₂ :=
    (card_le_card inter_subset_right).trans (card_image_le.trans_eq card_univ)
  have hsize : (used C.pick univ∩H).card ≤ Fintype.card L₁ :=
    (card_le_card inter_subset_right).trans (card_image_le.trans_eq card_univ)
  simp only [card_univ] at bound
  norm_num [Nat.factorial]
  exact bound.trans (by gcongr)

end
end KKEntropy.Questions.FlatCounts
