import EvenDegeneracy.Random.GraphLaw

namespace NearlyEven
open Finset EvenDegeneracy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def edgeBit (G : SimpleGraph V) (x y : V) : Bit := if G.Adj x y then 1 else 0

omit [DecidableEq V] in
theorem edgeBit_comm (G : SimpleGraph V) (x y : V) : edgeBit G x y=edgeBit G y x := by
  simp only [edgeBit,G.adj_comm x y]

omit [DecidableEq V] in
@[simp] theorem edgeBit_self (G : SimpleGraph V) (x : V) : edgeBit G x x=0 := by simp [edgeBit]

def flip (G : SimpleGraph V) (labels : V→Bit) (v w : V) : Bit := labels w+edgeBit G w v

def labelAfter (G : SimpleGraph V) (labels : V→Bit) (selected : Finset V) (w : V) : Bit :=
  labels w+∑v∈selected,edgeBit G w v

omit [DecidableEq V] in
theorem sum_edges (G : SimpleGraph V) (S : Finset V) (v : V) :
    (∑ w∈S,edgeBit G v w)=(neighborCount G S v:Bit) := by
  unfold neighborCount edgeBit
  simp only [← sum_filter, sum_const, nsmul_one]

omit [DecidableEq V] in
@[simp] theorem labelAfter_empty (G : SimpleGraph V) (labels : V→Bit) :
    labelAfter G labels ∅=labels := by funext w; simp [labelAfter]

theorem labelAfter_union (G : SimpleGraph V) (labels : V→Bit) {A B : Finset V} (dis : Disjoint A B) :
    labelAfter G labels (A∪B)=labelAfter G (labelAfter G labels A) B := by
  funext w
  simp [labelAfter,sum_union dis,add_assoc]

/-- A run consumes the vertices in its legal prefix from left to right. Labels
on vertices outside the remaining set are kept for the cumulative-label identity. -/
inductive Run (G : SimpleGraph V) : Finset V → (V→Bit) → Finset V → (V→Bit) → Prop
  | refl (S labels) : Run G S labels S labels
  | step {S labels T final} (v : V) (mem : v∈S) (legal : labels v=0)
      (rest : Run G (S.erase v) (flip G labels v) T final) : Run G S labels T final

def Good (G : SimpleGraph V) (S : Finset V) (labels : V→Bit) := ∃ final, Run G S labels ∅ final

theorem Run.subset {G : SimpleGraph V} {S labels T final} (run : Run G S labels T final) : T⊆S := by
  induction run with
  | refl => exact Subset.rfl
  | step v mem legal rest ih => exact ih.trans (erase_subset ..)

theorem Run.trans {G : SimpleGraph V} {S labels T mid R final}
    (run : Run G S labels T mid) (rest : Run G T mid R final) : Run G S labels R final := by
  induction run with
  | refl => exact rest
  | step v mem legal _ ih => exact .step v mem legal (ih rest)

theorem Run.finished {G : SimpleGraph V} {S labels T mid} (run : Run G S labels T mid)
    (rest : Good G T mid) : Good G S labels := by
  obtain ⟨final,done⟩ := rest
  exact ⟨final,run.trans done⟩

theorem Run.labels {G : SimpleGraph V} {S labels T final} (run : Run G S labels T final) :
    final=labelAfter G labels (S\T) := by
  induction run with
  | refl => simp
  | @step S labels T final v mem legal rest ih =>
    have absent : v∉T := fun h=>notMem_erase _ _ (rest.subset h)
    have diff : S\T=insert v ((S.erase v)\T) := by ext w; simp only [mem_sdiff,mem_insert,mem_erase]; grind
    rw [diff,ih]
    funext w
    simp only [labelAfter,flip,sum_insert (show v∉(S.erase v)\T by simp),add_assoc]

theorem Run.congr_graph {G H : SimpleGraph V} {S labels T final} (run : Run G S labels T final)
    (edges : ∀ u∈S,∀ v∈S,G.Adj u v ↔ H.Adj u v) {other : V→Bit} (same : ∀v∈S,labels v=other v) :
    ∃ out, Run H S other T out ∧ ∀v∈T,final v=out v := by
  induction run generalizing other with
  | refl S labels => exact ⟨other,.refl ..,same⟩
  | @step S labels T final v mem legal rest ih =>
    obtain ⟨out,run,agree⟩ := ih (fun u hu w hw=>edges u (mem_of_mem_erase hu) w (mem_of_mem_erase hw))
      (other:=flip H other v) (fun w hw=>by
        simp only [flip,edgeBit,same w (mem_of_mem_erase hw),edges w (mem_of_mem_erase hw) v mem])
    exact ⟨out,.step v mem ((same v mem).symm.trans legal) run,agree⟩

theorem Good.congr {G H : SimpleGraph V} {S : Finset V} {labels other : V→Bit}
    (h : Good G S labels) (edges : ∀u∈S,∀v∈S,G.Adj u v ↔ H.Adj u v)
    (same : ∀v∈S,labels v=other v) : Good H S other := by
  obtain ⟨_,run⟩ := h
  obtain ⟨out,rest,_⟩ := run.congr_graph edges same
  exact ⟨out,rest⟩

def stateParity (G : SimpleGraph V) (S : Finset V) (labels : V→Bit) : Bit :=
  ((G.induce (S:Set V)).edgeFinset.card:Bit)+∑v∈S,labels v

end
end NearlyEven
