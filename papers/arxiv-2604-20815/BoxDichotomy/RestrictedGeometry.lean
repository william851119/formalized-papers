import BoxDichotomy.DiagonalCount
import BoxDichotomy.Separation
import Mathlib.Data.Fin.Tuple.Sort

namespace BoxDichotomy.RestrictedProof
open Finset Diagonal
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] {V : P→Type*} [∀i,Fintype (V i)] (B : Family P V) (last : P)
abbrev Other (l : P) := {i : P // i≠l}
abbrev sizes (V : P→Type*) [∀i,Fintype (V i)] (l : P) := fun i : Other l=>Fintype.card (V i.val)

def labels (i : P) : Fin (Fintype.card (V i)) ≃ V i :=
  let e := (Fintype.equivFin (V i)).symm
  (Tuple.sort (fun k=>(B i (e k)).lo i)).trans e

omit [Fintype P] in
theorem labels_sorted (i : P) : Monotone (fun j=>(B i (labels B i j)).lo i) :=
  Tuple.monotone_sort (fun k=> (B i ((Fintype.equivFin (V i)).symm k)).lo i)

omit [∀i,Fintype (V i)] in
theorem fixed_hi {i : P} (v : V i) (dir : HasDirections B canonical) : (B i v).hi i=(B i v).lo i := by
  apply le_antisymm _ ((B i v).valid i)
  apply le_of_not_gt
  intro nonflat
  have m := ((B i v).mem_directions i).mpr nonflat
  rw [dir] at m
  simp [canonical] at m

/-- Strip out the last part after sorting each fixed-coordinate axis. -/
def axes (rest : Restricted B last) : Axes (Other last) (V last) (sizes V last) where
  axis i j := (B i (labels B i j)).lo i
  sorted i := labels_sorted B i
  bot i j := (B i (labels B i j)).lo last
  top i j := (B i (labels B i j)).hi last
  common w := by
    obtain ⟨x,h⟩ := rest.2 (fun i=>labels B i (w i))
    exact ⟨x last,fun i=>h i last⟩
  lo h i := (B last h).lo i
  hi h i := (B last h).hi i
  height h := (B last h).lo last

def word (v : ∀i,V i) : Grid (sizes V last) := fun i=>(labels B i).symm (v i)

theorem restricted_edge (rest : Restricted B last) (v : ∀i,V i) :
    Edge B v ↔ (axes B last rest).Inc (v last) (word B last v) := by
  rw [canonical_edge B rest.1.1 v]
  change (∀ i j, _) ↔ (∀i : Other last, _ ∧ _) ∧ ∀i : Other last,_ ∧ _
  simp only [axes,word,Equiv.apply_symm_apply]
  constructor
  · intro h
    exact ⟨fun i=>h last i,fun i=>h i last⟩
  · rintro ⟨hl,hr⟩ i j
    by_cases il : i=last
    · subst i
      by_cases jl : j=last
      · subst j; exact ⟨le_rfl,(B last (v last)).valid last⟩
      · exact hl ⟨j,jl⟩
    · by_cases jl : j=last
      · subst j; exact hr ⟨i,il⟩
      · obtain ⟨x,hx⟩ := rest.2 (fun z=>v z.val)
        have val := hx ⟨j,jl⟩ j
        have hj := fixed_hi B (v j) rest.1.1
        change (B j (v j)).lo j≤x j ∧ x j≤(B j (v j)).hi j at val
        rw [hj] at val
        have eq : x j=(B j (v j)).lo j := le_antisymm val.2 val.1
        simpa only [←eq] using hx ⟨i,il⟩ j

theorem restricted_free {t : ℕ} (rest : Restricted B last) (free : Free B t) : (axes B last rest).FreeAxes t := by
  rintro ⟨S,T,sc,tc,all⟩
  let part (i : Other last) := (T i).map (labels B i).toEmbedding
  let F := (Equiv.piSplitAt last (fun i=>Finset (V i))).symm (S,part)
  have atLast : F last=S := by simp [F,Equiv.piSplitAt]
  have atOther (i : Other last) : F i=part i := by simp [F,Equiv.piSplitAt,i.prop]
  apply free
  refine ⟨F,fun i=>?_,fun v mem=>(restricted_edge B last rest v).mpr (all _ ?_ _ ?_)⟩
  · by_cases e : i=last
    · subst i; simpa only [atLast] using sc
    · exact (congrArg card (atOther ⟨i,e⟩)).trans ((card_map _).trans (tc _))
  · simpa only [atLast] using mem last
  · intro i
    have m := mem i.val
    rw [atOther i] at m
    exact (mem_map_equiv.mp m)

def toGrid : (∀i,V i) ≃ (V last × Grid (sizes V last)) :=
  (Equiv.piSplitAt last V).trans
    ((Equiv.refl _).prodCongr (Equiv.piCongrRight fun i : Other last=>(labels B i).symm))

theorem restricted_count (rest : Restricted B last) : edgeCount B=(axes B last rest).count := by
  letI : DecidableEq (Other last) := Classical.decEq _
  let e := toGrid B last
  have eq := e.sum_comp (fun z=>if (axes B last rest).Inc z.1 z.2 then 1 else (0:ℕ))
  rw [Fintype.sum_prod_type] at eq
  simp only [edgeCount,Axes.count,card_filter]
  apply Eq.trans _ eq
  apply sum_congr rfl
  intro v _
  exact if_congr (restricted_edge B last rest v) rfl rfl
end
end BoxDichotomy.RestrictedProof
