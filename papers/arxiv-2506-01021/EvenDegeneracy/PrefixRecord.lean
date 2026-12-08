import EvenDegeneracy.NextRound
import EvenDegeneracy.OldQueries
import EvenDegeneracy.RecordBounds
import EvenDegeneracy.Stars.GraphCoordinates

namespace EvenDegeneracy.UW.Prefix
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

/-- The event that a second graph produces this refined prefix observation. -/
def sameRecord (A P : Finset V) (G : SimpleGraph V) :=
  observation G F.B F.hs F.targets false A P (F.grid false).sigma =
  observation F.G F.B F.hs F.targets false A P (F.grid false).sigma

theorem sameRecord_bits (A P : Finset V) (covers : ∀u∈F.targets,u∈P) (x : Pair V → Bit) :
    F.sameRecord A P (decode x) ↔
      rowBits (F.fullRows false A P) x=rowBits (F.fullRows false A P) (encode F.G) ∧
      inside (F.raw false A) x=inside (F.raw false A) (encode F.G) := by
  rw [sameRecord,eq_comm,observation_iff F false A P covers]
  have en : encode (decode x)=x := (edgeCoordinates V).left_inv x
  simp only [edgeParity,en]
  constructor
  · rintro ⟨raw,rows⟩
    exact ⟨funext (fun j => (rows j).symm), funext (fun e => (raw e.val e.property).symm)⟩
  · rintro ⟨rows,raw⟩
    exact ⟨fun e he => (congrFun raw ⟨e,he⟩).symm,fun j => (congrFun rows j).symm⟩

theorem readout_reveals (A P : Finset V) (covers : ∀u∈F.targets,u∈P) (aP : A⊆P)
    (G : SimpleGraph V) (same : F.sameRecord A P G) : revealed A G=revealed A F.G := by
  obtain ⟨raw,rows⟩ := (observation_iff F false A P covers G).mp same.symm
  unfold revealed
  refine Prod.ext ?_ (Prod.ext (funext (fun a => ?_)) ?_)
  · ext a b
    change G.Adj a.val b.val ↔ F.G.Adj a.val b.val
    by_cases eq : a.val=b.val
    · simp [eq]
    · let e := pair a.val b.val eq
      have h := raw e (mem_union_left _ ((mem_between ..).mpr ⟨a.val,a.property,b.val,b.property,rfl⟩))
      simpa [encode,e,pair] using (show encode G e=1 ↔ encode F.G e=1 by rw [h])
  · let j : (F.grid false).Index P := some (.inl ⟨a.val,aP a.property⟩)
    have h := rows j
    change edgeParity F.G (star a.val (F.principalLive A a.val))=edgeParity G (star a.val (F.principalLive A a.val)) at h
    simpa [principalLive,a.property,edgeParity_star] using h.symm
  · exact (Stars.total_encoded G).symm.trans ((rows none).symm.trans (Stars.total_encoded F.G))

theorem visit_record (A P : Finset V) (covers : ∀u∈F.targets,u∈P) (x : Pair V → Bit) :
    F.sameRecord A P (decode x) ↔
      inside (oldRows (F.visitRows P)) (rowBits (F.fullRows true A P) x)=
        inside (oldRows (F.visitRows P)) (rowBits (F.fullRows true A P) (encode F.G)) ∧
      inside (F.raw true A) x=inside (F.raw true A) (encode F.G) := by
  rw [F.sameRecord_bits A P covers,F.old_visit_iff]
  rfl

theorem pivot_record (A P : Finset V) (covers : ∀v∈F.targets,v∈P) (u : V) (fresh : u∉P) (x : Pair V → Bit) :
    let q := F.pivotRow (insert u P) ⟨u,mem_insert_self ..⟩
    let bits := rowBits (F.fullRows false A (insert u P))
    F.sameRecord A P (decode x) ↔
      inside (oldRows q) (bits x)=inside (oldRows q) (bits (encode F.G)) ∧
      inside (F.raw false A) x=inside (F.raw false A) (encode F.G) := by
  dsimp only
  rw [F.sameRecord_bits A P covers]
  apply and_congr_left'
  have prev := F.old_pivot_iff A P u fresh x (encode F.G)
  dsimp only at prev
  rw [←prev]
  constructor
  · intro h
    funext i
    apply h
    intro eq
    exact (mem_sdiff.mp i.property).2 (mem_map.mpr ⟨(),mem_univ _,eq.symm⟩)
  · intro h i off
    have hv : i∈oldRows (F.pivotRow (insert u P) ⟨u,mem_insert_self ..⟩) := by
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      rintro found
      obtain ⟨k,_,eq⟩ := mem_map.mp found
      exact off eq.symm
    exact congrFun h ⟨i,hv⟩

end
end EvenDegeneracy.UW.Prefix
