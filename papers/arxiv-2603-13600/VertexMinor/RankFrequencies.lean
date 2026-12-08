import VertexMinor.Gram
import VertexMinor.RankRecurrence
import VertexMinor.Fourier

namespace VertexMinor.Mixing
open SimpleGraph EvenDegeneracy.Random CliquePowers.Entropy Finset Matrix
open scoped Classical
noncomputable section
variable {s : ℕ}
abbrev Masks (s : ℕ) := Finset (Pair (Fin s))

private theorem mask_injective : Function.Injective (maskGraph (U:=Fin s)) := by
  intro A B h
  have bits : (fun e : Pair (Fin s) => if e∈A then (1:Bit) else 0)=
      (fun e => if e∈B then 1 else 0) := (edgeCoordinates (Fin s)).injective (by simpa [maskGraph,edgeCoordinates] using h)
  ext d
  have eq : (if d∈A then (1:Bit) else 0)=(if d∈B then 1 else 0) := congrFun bits d
  by_cases ha : d∈A <;> by_cases hb : d∈B <;> simp_all

private theorem mask_positive (S : Masks s) (hne : S≠∅) : 0<graphRank (maskGraph S) := by
  apply Nat.pos_of_ne_zero
  intro rank
  have bot := (rank_zero_iff _).mp rank
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
  have hit : e.val∈(maskGraph S).edgeSet := (decode_edge _ e).mpr (if_pos he)
  simp [bot] at hit

/-- Group nontrivial Fourier characters by the binary rank of their graph. -/
theorem frequency_sum (f : Masks s→ℝ) (bound : ℕ→ℝ) (nonneg : ∀ a,0≤bound a)
    (le : ∀ S : Masks s,S≠∅ → f S≤bound (graphRank (maskGraph S))) :
    ∑ S∈(univ : Finset (Masks s)).erase ∅,f S ≤
      ∑ i∈range s,(rankCount s (i+1):ℝ)*bound (i+1) := by
  let masks := (univ : Finset (Masks s)).erase ∅
  let rk (S : Masks s) := graphRank (maskGraph S)
  have pos {S : Masks s} (h : S∈masks) : 0<rk S :=
    mask_positive S (ne_of_mem_erase h)
  have into : ∀ S∈masks,rk S-1∈range s := by
    intro S h
    have large := pos h
    have upper : rk S≤s := by simpa only [rk,graphRank,Fintype.card_fin] using
      ((maskGraph S).adjMatrix (ZMod 2)).rank_le_card_width
    exact mem_range.mpr (by omega)
  change (∑ S∈masks,f S)≤_
  rw [←sum_fiberwise_of_maps_to into (fun S => f S)]
  apply sum_le_sum
  intro i _
  let T := masks.filter (fun S => rk S-1=i)
  have eq {S : Masks s} (h : S∈T) : rk S=i+1 := by
    obtain ⟨hs,group⟩ := mem_filter.mp h
    have positive := pos hs
    change rk S-1=i at group
    omega
  have count : T.card ≤ rankCount s (i+1) := by
    apply card_le_card_of_injOn maskGraph _ mask_injective.injOn
    intro S h
    exact mem_filter.mpr ⟨mem_univ _,eq h⟩
  calc ∑ S∈T,f S ≤ ∑ _S∈T,bound (i+1) := by
         apply sum_le_sum
         intro S h
         exact (eq h) ▸ le S (ne_of_mem_erase (mem_filter.mp h).1)
       _ = (T.card:ℝ)*bound (i+1) := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (nonneg _)

end
end VertexMinor.Mixing
