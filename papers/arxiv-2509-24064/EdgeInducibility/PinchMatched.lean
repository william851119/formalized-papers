import EdgeInducibility.Pinch
import EdgeInducibility.LocalMatching
import EdgeInducibility.LocalRelabel

namespace EdgeInducibility.Pinch
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

theorem copies_le (L : LocalGraph V) (simple : L.SignedSimple) (H : SimpleGraph W) :
    EdgeInducibility.copies L.matched H ≤ L.copies (host H) := by
  let domain := EdgeInducibility.copySets L.matched H
  have paired (S : domain) : ∃ P : Finset H.edgeSet,
      P∈L.copySets (host H) ∧ covered H P=S.val := by
    obtain ⟨f⟩ := (EdgeInducibility.mem_copySets ..).mp S.prop
    have vert (u : V) : H.Adj (f (u,false)).val (f (u,true)).val :=
      f.map_rel_iff.mpr (Or.inl ⟨rfl,Bool.false_ne_true⟩)
    have cross (u v : V) (ne : u≠v) (i j : Bool) : L.mult (u,i) (v,j) =
        if H.Adj (f (u,i)).val (f (v,j)).val then 1 else 0 := by
      have adj : H.Adj (f (u,i)).val (f (v,j)).val ↔ 0<L.mult (u,i) (v,j) := by
        change (H.induce (S.val:Set W)).Adj _ _ ↔ _
        rw [f.map_rel_iff]
        simp [LocalGraph.matched,ne]
      have one := simple (u,i) (v,j)
      split <;> rename_i h
      · have := adj.mp h; omega
      · have := mt adj.mpr h; omega
    obtain ⟨P,iso,eq⟩ := encode_copy H L f.toEquiv vert cross
    exact ⟨P,LocalGraph.mem_copySets.mpr iso,eq⟩
  choose P inside recover using paired
  let image (S : domain) : L.copySets (host H) := ⟨P S,inside S⟩
  have inj : Function.Injective image := by
    intro S T h
    exact Subtype.ext ((recover S).symm.trans ((congrArg (covered H) (congrArg Subtype.val h)).trans (recover T)))
  simpa only [Fintype.card_coe,domain,EdgeInducibility.copies,LocalGraph.copies] using
    Fintype.card_le_of_injective image inj

/-- The pointwise upper bound on the m-edge extremal count in Theorem 4.12. -/
theorem extremum_le (L : LocalGraph V) (simple : L.SignedSimple) (m : ℕ) :
    edgeExtremum L.matched m≤L.extremum m false := by
  apply csSup_le'
  rintro z ⟨n,H,edges,rfl⟩
  have h := (copies_le L simple H).trans (L.count_le_extremum_card false (host H) (by simp))
  simpa only [H.card_edgeSet,edges] using h

end
end EdgeInducibility.Pinch
