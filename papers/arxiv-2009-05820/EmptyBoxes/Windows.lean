import EmptyBoxes.Representatives

namespace EmptyBoxes
open Finset

/-- Left endpoints whose half-open window hits a prescribed finite set. -/
def hitStarts (M H : ℕ) (Y : Finset ℕ) :=
  (range M).filter fun x => ∃ y∈Y, x≤y ∧ y<x+H

theorem disjoint_windows {M H : ℕ} (Y : Finset ℕ) (sub : ∀ y∈Y, y<M)
    (sep : ∀ y∈Y, ∀ z∈Y, y<z → y+H≤z) :
    (Y.card-1)*H ≤ (hitStarts M H Y).card := by
  let W := Y.filter (fun y => H≤y)
  have one : (Y.filter (fun y => ¬H≤y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
    rcases lt_trichotomy y z with h|h|h
    · have := sep y hy1 z hz1 h; omega
    · exact h
    · have := sep z hz1 y hy1 h; omega
  have cnt : Y.card-1 ≤ W.card := by
    have eq := Finset.card_filter_add_card_filter_not (s:=Y) (fun y => H≤y)
    change _≤(Y.filter (fun y => H≤y)).card
    omega
  let f (a : W × Fin H) : ℕ := a.1.val-a.2.val
  have mem (a : W × Fin H) : f a∈hitStarts M H Y := by
    obtain ⟨hy,lower⟩ := mem_filter.mp a.1.property
    have hh := a.2.isLt
    have upper := sub _ hy
    refine mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) upper),a.1.val,hy,by dsimp [f]; omega⟩
  have inj : Function.Injective (fun a : W × Fin H => (⟨f a,mem a⟩ : hitStarts M H Y)) := by
    intro a b e
    have eq := congrArg Subtype.val e
    change a.1.val-a.2.val=b.1.val-b.2.val at eq
    obtain ⟨ha,la⟩ := mem_filter.mp a.1.property
    obtain ⟨hb,lb⟩ := mem_filter.mp b.1.property
    have h₁ := a.2.isLt
    have h₂ := b.2.isLt
    have same : a.1.val=b.1.val := by
      rcases lt_trichotomy a.1.val b.1.val with h|h|h
      · have := sep _ ha _ hb h; omega
      · exact h
      · have := sep _ hb _ ha h; omega
    exact Prod.ext (Subtype.ext same) (Fin.ext (by omega))
  refine (Nat.mul_le_mul_right H cnt).trans ?_
  simpa using Fintype.card_le_of_injective _ inj

theorem representative_sep {d : ℕ} {p : Fin d → ℕ} (t : TypeCode (∏ i,p i)) (T : Descriptor p)
    {y z : ℕ} (hy : y∈representative t T) (hz : z∈representative t T) (h : y<z) :
    y+typeD t≤z := by
  obtain ⟨_,i,_,rfl⟩ := (representative_spec _ _ _).mp hy
  obtain ⟨_,j,_,rfl⟩ := (representative_spec _ _ _).mp hz
  have ij : i<j := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left h)
  have := Nat.mul_le_mul_right (typeD t) ij
  rw [Nat.succ_mul] at this
  omega

/-- Claims 5 and 10, allowing a scale factor s for the original construction.
The probability is the fraction of hit starts among the s·2γ¹⁵ possibilities. -/
theorem window_probability {g s : ℕ} (Y : Finset ℕ)
    (cutoff : ∀ y∈Y, y<s*(2*g^15)) (sep : ∀ y∈Y, ∀ z∈Y, y<z → y+s*g^8≤z)
    (count : g^4+16≤16*Y.card) :
    s*(2*g^15) ≤ (32*g^3)*(hitStarts (s*(2*g^15)) (s*g^8) Y).card := by
  have lower := disjoint_windows Y cutoff sep
  have num : g^4 ≤ 16*(Y.card-1) := by omega
  calc _ = (2*s*g^11)*g^4 := by ring
       _ ≤ (2*s*g^11)*(16*(Y.card-1)) := Nat.mul_le_mul_left _ num
       _ = (32*g^3)*((Y.card-1)*(s*g^8)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ lower

/-- Every representative used by the algorithm has enough hitting windows. -/
theorem claim10 {d : ℕ} {p : Fin d → ℕ} (t : TypeCode (∏ i,p i)) (T : Descriptor p)
    (sep : (∏ i,p i)^8≤typeD t) (count : (∏ i,p i)^4+16≤16*(representative t T).card) :
    2*(∏ i,p i)^15 ≤ (32*(∏ i,p i)^3)*(hitStarts (2*(∏ i,p i)^15) ((∏ i,p i)^8) (representative t T)).card := by
  simpa only [one_mul] using window_probability (g:=∏ i,p i) (s:=1) (representative t T)
    (fun y hy => by simpa only [one_mul] using ((representative_spec _ _ _).mp hy).1)
    (fun y hy z hz yz => by rw [one_mul]; exact (Nat.add_le_add_left sep y).trans (representative_sep t T hy hz yz)) count

end EmptyBoxes
