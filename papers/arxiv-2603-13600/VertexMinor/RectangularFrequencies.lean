import VertexMinor.RectangularForm
import VertexMinor.RankFrequencies

namespace VertexMinor.Bipartite
open Finset Matrix SimpleGraph EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def frequencyRank (S : Finset (I×J)) := graphRank (maskGraph (S.map (edgeEmbedding I J)))

private theorem freq_inj : Function.Injective (fun S : Finset (I×J)=>maskGraph (S.map (edgeEmbedding I J))) := by
  intro S T eq
  apply (Finset.map_injective (edgeEmbedding I J))
  have h : (fun e : Pair (I⊕J)=>if e∈S.map (edgeEmbedding I J) then (1:Bit) else 0)=_ :=
    (edgeCoordinates (I⊕J)).injective (a₂:=fun e=>if e∈T.map (edgeEmbedding I J) then 1 else 0) (by simpa [maskGraph,edgeCoordinates] using eq)
  ext e
  have b : (if e∈S.map (edgeEmbedding I J) then (1:Bit) else 0)=(if e∈T.map (edgeEmbedding I J) then 1 else 0) := congrFun h e
  by_cases l : e∈S.map (edgeEmbedding I J) <;> by_cases r : e∈T.map (edgeEmbedding I J) <;>
    simp only [l,r,if_true,if_false] at b ⊢ <;> trivial

private theorem freq_pos (S : Finset (I×J)) (ne : S≠∅) : 0<frequencyRank S := by
  apply Nat.pos_of_ne_zero
  intro z
  have empty := (rank_zero_iff _).mp z
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  have mem := Finset.mem_map_of_mem (edgeEmbedding I J) he
  have hit : (edgeEmbedding I J e).val ∈ (maskGraph (S.map (edgeEmbedding I J))).edgeSet :=
    (decode_edge _ _).mpr (if_pos mem)
  simp [empty] at hit

/-- Group rectangle masks by the rank of their bipartite frequency graph.
Relabeling the graph injects each fiber into the rank class counted in Theorem 2.2. -/
theorem rect_frequency_sum (f : Finset (I×J)→ℝ) (b : ℕ→ℝ) (nonneg : ∀a,0≤b a)
    (bound : ∀S,S≠∅→f S≤b (frequencyRank S)) :
    let s := Fintype.card (I⊕J)
    ∑S∈(univ:Finset (Finset (I×J))).erase ∅,f S ≤ ∑i∈range s,(rankCount s (i+1):ℝ)*b (i+1) := by
  intro s
  let e := Fintype.equivFin (I⊕J)
  let G (S : Finset (I×J)) := maskGraph (S.map (edgeEmbedding I J))
  let masks := (univ:Finset (Finset (I×J))).erase ∅
  have rk (S) : graphRank (e.simpleGraph (G S))=frequencyRank S := by
    change (((G S).adjMatrix Bit).submatrix e.symm e.symm).rank = _
    exact Matrix.rank_submatrix _ _ _
  have into (S) (h : S∈masks) : frequencyRank S-1∈range s := by
    have pos := freq_pos S (ne_of_mem_erase h)
    have top := ((G S).adjMatrix Bit).rank_le_card_width
    change frequencyRank S ≤ s at top
    apply mem_range.mpr
    omega
  rw [←sum_fiberwise_of_maps_to into f]
  apply sum_le_sum
  intro i _
  let F := masks.filter (fun S=>frequencyRank S-1=i)
  have num {S} (h : S∈F) : frequencyRank S=i+1 := by
    obtain ⟨live,h⟩ := mem_filter.mp h
    have pos := freq_pos S (ne_of_mem_erase live)
    change frequencyRank S-1=i at h
    omega
  have size : F.card≤rankCount s (i+1) := by
    apply card_le_card_of_injOn (fun S=>e.simpleGraph (G S)) _ (e.simpleGraph.injective.comp freq_inj).injOn
    intro S h
    exact mem_filter.mpr ⟨mem_univ _,(rk _).trans (num h)⟩
  calc
    ∑S∈F,f S ≤ ∑_∈F,b (i+1) := sum_le_sum fun S h=>(num h) ▸ bound S (ne_of_mem_erase (mem_filter.mp h).1)
    _ = (F.card:ℝ)*b (i+1) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (nonneg _)

end
end VertexMinor.Bipartite
