import BrownErdosSos.WalkSelection

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {d t z : ℕ} {h : Finset V}

structure EndOverlap (W : DiamondWalk H t z) (h : Finset V) : Prop where
  length : 2≤z
  common : W.piece 0∩W.piece (z-1)={h}
  apart : ∀i j,i<j → j<z → (i≠0 ∨ j≠z-1) → Disjoint (W.piece i) (W.piece j)

variable {W : DiamondWalk H t z}

theorem EndOverlap.shared (E : EndOverlap W h) : h∈W.piece 0 ∧ h∈W.piece (z-1) :=
  mem_inter.mp (E.common.symm ▸ mem_singleton_self h)

theorem EndOverlap.cross {U : ℕ→Graph V} (E : EndOverlap W h) (sub : ∀ i,i<z → U i⊆W.piece i)
    {i j : ℕ} (ij : i<j) (jz : j<z) {x : Finset V} (xi : x∈U i) (xj : x∈U j) :
    i=0 ∧ j=z-1 ∧ x=h := by
  have ei := sub i (ij.trans jz) xi
  have ej := sub j jz xj
  have ends : i=0 ∧ j=z-1 := by
    by_contra! no
    exact disjoint_left.mp (E.apart i j ij jz (or_iff_not_imp_left.mpr (by
      intro atZero; exact no (by simpa using atZero)))) ei ej
  obtain ⟨rfl,rfl⟩ := ends
  exact ⟨rfl,rfl,mem_singleton.mp (E.common ▸ mem_inter.mpr ⟨ei,ej⟩)⟩

theorem EndOverlap.interval_disjoint (E : EndOverlap W h) {a b} (bz : b≤z)
    (proper : 0<a ∨ b<z) : ∀i j,a≤i → i<j → j<b → Disjoint (W.piece i) (W.piece j) :=
  fun i j ai ij jb=>E.apart i j ij (by omega) (by omega)

theorem EndOverlap.end_pair (E : EndOverlap W h) {U : ℕ→Graph V} (sub : ∀ i,i<z → U i⊆W.piece i)
    {a b : ℕ} (ab : a≤b) :
    ∀x∈batch U 0 a∩batch U b z,x=h ∧ x∈U 0 ∧ x∈U (z-1) := by
  intro x mem
  obtain ⟨xi,xj⟩ := mem_inter.mp mem
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp xi
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp xj
  obtain ⟨_,ia⟩ := mem_Ico.mp hi
  obtain ⟨bj,jz⟩ := mem_Ico.mp hj
  obtain ⟨eq,eq',same⟩ := E.cross sub (show i<j by omega) jz xi xj
  exact ⟨same,eq ▸ xi,eq' ▸ xj⟩

theorem EndOverlap.end_count (E : EndOverlap W h) {U : ℕ→Graph V} (sub : ∀ i,i<z → U i⊆W.piece i)
    {a b : ℕ} (az : 0<a) (ab : a≤b) (bz : b<z) (first : h∈U 0) (last : h∈U (z-1)) :
    (batch U 0 a∪batch U b z).card+1=
      segment (fun i=>(U i).card) 0 a+segment (fun i=>(U i).card) b z := by
  have common : batch U 0 a∩batch U b z={h} := by
    apply Subset.antisymm
    · exact fun x hx=>mem_singleton.mpr (E.end_pair sub ab x hx).1
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨batch_mem le_rfl az first,
        batch_mem (by omega) (by omega) last⟩)
  have dis {l r} (rz : r≤z) (proper : 0<l ∨ r<z) :
      (batch U l r).card=segment (fun i=>(U i).card) l r := by
    exact batch_card (fun i j li ij jr=>(E.interval_disjoint rz proper i j li ij jr).mono
      (sub i (by omega)) (sub j (by omega)))
  simpa only [common,card_singleton,dis (l:=0) (r:=a) (by omega) (by omega),
    dis (l:=b) (r:=z) le_rfl (by omega)] using card_union_add_card_inter (batch U 0 a) (batch U b z)

theorem EndOverlap.full_count (E : EndOverlap W h) {U : ℕ→Graph V} (sub : ∀ i,i<z → U i⊆W.piece i)
    (first : h∈U 0) (last : h∈U (z-1)) :
    (batch U 0 z).card+1=segment (fun i=>(U i).card) 0 z := by
  have pos := E.length
  have zl : z-1+1=z := by omega
  have split : batch U 0 z=batch U 0 (z-1)∪batch U (z-1) z := by
    have lastBatch : batch U (z-1) z=U (z-1) := zl ▸ batch_unit U (z-1)
    rw [lastBatch]; exact zl ▸ batch_succ U (Nat.zero_le (z-1))
  rw [split,← segment_split (fun i=>(U i).card) (Nat.zero_le (z-1)) (Nat.sub_le ..)]
  exact E.end_count sub (by omega) le_rfl (by omega) first last

theorem EndOverlap.strict_span (E : EndOverlap W h) (un : Uniform H (d+t)) {U : ℕ→Graph V}
    (sub : ∀ i,i<z → U i⊆W.piece i) (main : ∀i,i<z → (W.run i).main⊆U i)
    (tight : ∀i,i<z → (vertices (U i)).card≤d*(U i).card+t)
    (first : h∈U 0) (last : h∈U (z-1)) :
    (vertices (batch U 0 z)).card<d*(batch U 0 z).card+t := by
  let l := z-1
  have pos := E.length
  have lt : l<z := by dsimp [l]; omega
  have nz : 0<l := by dsimp [l]; omega
  have next : l+1=z := by dsimp [l]; omega
  let A := batch U 0 l
  have val := batch_cap W nz lt.le (fun i _ hi=>main i (hi.trans lt)) (fun i _ hi=>tight i (hi.trans lt))
  have pA : W.mark l⊆vertices A := by
    have atLast := ((W.outgoing (l-1) (by omega)).trans (vertices_mono (main _ (by omega)))).trans
      (vertices_mono (batch_mem (F:=U) (a:=0) (b:=l) (Nat.zero_le (l-1)) (by omega)))
    simpa [show l-1+1=l by omega] using atLast
  have pL := (W.incoming l lt).trans (vertices_mono (main l lt))
  have hA : h⊆vertices A := edge_subset_vertices (batch_mem le_rfl nz first)
  have hL : h⊆vertices (U l) := edge_subset_vertices last
  have hh := (W.legal 0 (by omega)).inside (sub _ (by omega) first)
  have more : h.card<(vertices A∩vertices (U l)).card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_inter hA hL,?_⟩)
    intro eq
    have cover : W.mark l⊆h := eq.symm ▸ subset_inter pA pL
    exact W.missing l lt.le (mem_shadow.mpr ⟨h,hh,cover,W.arity l lt.le⟩)
  rw [un _ hh] at more
  have count := congrArg (d*·) (E.full_count sub first last)
  have cap : segment (fun i=>(U i).card) 0 z=segment (fun i=>(U i).card) 0 l+(U l).card :=
    next ▸ segment_succ _ (Nat.zero_le l)
  rw [cap,Nat.mul_add,Nat.mul_one,Nat.mul_add] at count
  have st : batch U 0 z=A∪U l := next ▸ batch_succ U (Nat.zero_le l)
  have balance := card_union_add_card_inter (vertices A) (vertices (U l))
  rw [← vertices_union,← st] at balance
  have lastT := tight l lt
  change (vertices A).card≤_ at val
  omega

end
end BrownErdosSos.EvenUpper
