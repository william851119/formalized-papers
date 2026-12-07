import ConvexHoles.CriticalIslands

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem dividedHoles_swap (A B : Finset (Space 2)) : dividedHoles A B = dividedHoles B A := by
  ext H
  simp [dividedHoles,union_comm,and_left_comm,and_comm,and_assoc]

/-- Keep all left points and the first k right points in a strict separating
coordinate. Each removed point is the unique rightmost remaining point. -/
theorem trim_right_side (A B : Finset (Space 2)) (ha : A.Nonempty) (k : ℕ) (hk : k≤B.card)
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀ a∈A,∀ b∈B,L a<L b) :
    ∃ D ⊆ B, D.card=k ∧ dividedHoles A D ⊆ dividedHoles A B := by
  by_cases done : B.card=k
  · exact ⟨B,Subset.rfl,done,Subset.rfl⟩
  have hb : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨E,inj,_,sep'⟩ := signature_coordinates A B ha hb L sep
  let f : Space 2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj 0).toLinearMap.comp E.toLinearMap
  obtain ⟨b,mem,maximal⟩ := exists_max_image B f hb
  let U := B.erase b
  have sub : A∪U ⊆ A∪B := union_subset_union_right (erase_subset ..)
  have order (x) (hx : x∈A∪U) (z) (hz : z∈A∪B) (out : z∉A∪U) : f x < f z := by
    have eq : z=b := by
      by_contra ne
      rcases mem_union.mp hz with za|zb
      · exact out (mem_union_left _ za)
      · exact out (mem_union_right _ (mem_erase.mpr ⟨ne,zb⟩))
    subst z
    rcases mem_union.mp hx with xa|xu
    · exact sep' x xa b mem
    · obtain ⟨ne,xb⟩ := mem_erase.mp xu
      exact lt_of_le_of_ne (maximal x xb) (fun e => ne (inj (mem_union_right A xb) (mem_union_right A mem) e))
  have sz : k≤U.card := by change k≤(B.erase b).card; rw [card_erase_of_mem mem]; omega
  obtain ⟨D,du,cardD,keep⟩ := trim_right_side A U ha k sz L (fun a av z zu => sep a av z (erase_subset b B zu))
  exact ⟨D,du.trans (erase_subset ..),cardD,keep.trans (sub_divided Subset.rfl (erase_subset ..)
    (holes_of_separation sub f order 5))⟩
termination_by B.card
decreasing_by exact card_erase_lt_of_mem mem

def BothFiveDivided : Prop := ∀ A B : Finset (Space 2), GeneralPosition (A∪B) →
  (∃L : Space 2 →ₗ[ℝ] ℝ,∀a∈A,∀b∈B,L a<L b) → A.card=5 → B.card=5 →
  ¬ConvexPosition A → ¬ConvexPosition B → (dividedHoles A B).Nonempty

def LargeCriticalDivided : Prop := ∀ A B : Finset (Space 2), GeneralPosition (A∪B) →
  (∃L : Space 2 →ₗ[ℝ] ℝ,∀a∈A,∀b∈B,L a<L b) → 6≤A.card → 6≤B.card →
  ¬ConvexPosition A → ¬ConvexPosition B → CriticalSplit A B → (dividedHoles A B).Nonempty

private theorem five_many {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀ a∈A,∀b∈B,L a<L b)
    (ca : A.card=5) (many : 6≤B.card) (na : ¬ConvexPosition A)
    (small : FiniteDividedFromLeft 5 6) : (dividedHoles A B).Nonempty := by
  obtain ⟨D,db,cd,keep⟩ := trim_right_side A B (card_pos.mp (by omega)) 6 many L sep
  exact (abh_fourteen_of_certificate small A D (generalPosition_subset gp (union_subset_union_right db))
    ca cd L (fun a av b bv => sep a av b (db bv)) na).mono keep

/-- The final reduction of ABH §5.5. Its remaining geometric inputs are
the ten-point case and the contradiction for large critical splits. -/
theorem divided_pentagon_of_critical (ten : BothFiveDivided) (small : FiniteDividedFromLeft 5 6)
    (large : LargeCriticalDivided) : DividedPentagon := by
  intro A B gp separate ha hb na nb
  obtain ⟨L,sep⟩ := separate
  obtain ⟨C,ca,D,db,island,cc,cd,nc,nd,stop⟩ := peel_to_critical_or_five A B ha hb na nb
  have gp' := generalPosition_subset gp island.1
  have s (a) (av : a∈C) (b) (bv : b∈D) := sep a (ca av) b (db bv)
  suffices h : (dividedHoles C D).Nonempty from h.mono (sub_divided ca db (island.holes 5))
  by_cases eqC : C.card=5
  · by_cases eqD : D.card=5
    · exact ten C D gp' ⟨L,s⟩ eqC eqD nc nd
    · exact five_many gp' L s eqC (by omega) nc small
  by_cases eqD : D.card=5
  · rw [dividedHoles_swap]
    exact five_many (by simpa [union_comm] using gp') (-L)
      (fun b bv a av => neg_lt_neg (s a av b bv)) eqD (by omega) nd small
  exact large C D gp' ⟨L,s⟩ (by omega) (by omega) nc nd
    ((stop.resolve_left eqC).resolve_left eqD)

end
end ConvexHoles
