import NearlyEven.LabelParity
import NearlyEven.PrefixCoordinates

namespace NearlyEven.Prefix
open Finset EvenDegeneracy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [Fintype U] [Fintype V] in
theorem map_run (e : U↪V) (G : SimpleGraph V) (H : SimpleGraph U)
    (adj : ∀u v,H.Adj u v ↔ G.Adj (e u) (e v))
    {S T : Finset U} {l o : U→Bit} (run : Run H S l T o) {L : V→Bit}
    (same : ∀v∈S,l v=L (e v)) :
    ∃O, Run G (S.map e) L (T.map e) O := by
  induction run generalizing L with
  | refl S l => exact ⟨_,.refl ..⟩
  | @step S l T o v hv legal rest ih =>
    obtain ⟨O,done⟩ := ih (L:=flip G L (e v)) (fun w hw=>by
      simp only [flip,edgeBit,adj,same w (mem_of_mem_erase hw)])
    refine ⟨O,.step (e v) (mem_map_of_mem _ hv) ((same v hv).symm.trans legal) ?_⟩
    simpa only [map_erase] using done

theorem map_parity (e : U↪V) (G : SimpleGraph V) (H : SimpleGraph U)
    (adj : ∀u v,H.Adj u v ↔ G.Adj (e u) (e v))
    (S : Finset U) (l : U→Bit) (L : V→Bit) (same : ∀v∈S,l v=L (e v)) :
    stateParity H S l=stateParity G (S.map e) L := by
  induction S using Finset.induction_on generalizing l L with
  | empty => simp
  | @insert v S hv ih =>
    rw [stateParity_delete H l (mem_insert_self v S),map_insert,stateParity_delete G L (mem_insert_self ..),
      erase_insert hv,erase_insert (by simpa using hv),same v (mem_insert_self ..)]
    congr 1
    apply ih
    intro w hw
    simp only [flip,edgeBit,adj,same w (mem_insert_of_mem hw)]

section Pair
variable {W : Type} [Fintype W] [LinearOrder W]
theorem pair_parity (G : SimpleGraph W) {a b : W} (ab : a≠b) :
    stateParity G univ (fun _=>0)=edgeBit G a b+
      stateParity G (remaining a b) (labelAfter G (fun _=>0) {a,b}) := by
  have hb : b∈(univ : Finset W).erase a := by simp [ab.symm]
  rw [stateParity_delete G (fun _=>0) (mem_univ a),zero_add,
    stateParity_delete G (flip G (fun _=>0) a) hb]
  have s : ((univ : Finset W).erase a).erase b=remaining a b := by ext x; simp [and_comm]
  have labels : flip G (flip G (fun _=>0) a) b=labelAfter G (fun _=>0) {a,b} := by
    funext x; simp [flip,labelAfter,ab]
  rw [s,labels]
  simp only [flip,zero_add,edgeBit_comm G b a]

end Pair
end
end NearlyEven.Prefix
