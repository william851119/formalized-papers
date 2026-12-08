import BrownErdosSos.WalkSizes

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {d t k z : ℕ} {h : Finset V}
variable {W : DiamondWalk H t z}

def DiamondWalk.window (W : DiamondWalk H t z) (a n : ℕ) (inside : a+n≤z) : DiamondWalk H t n where
  run i := W.run (a+i)
  mark i := W.mark (a+i)
  legal _ hi := W.legal _ (by omega)
  different i j ord hi := W.different _ _ (by omega) (by omega)
  arity _ hi := W.arity _ (by omega)
  missing _ hi := W.missing _ (by omega)
  incoming _ hi := W.incoming _ (by omega)
  outgoing i hi := by simpa [Nat.add_assoc] using W.outgoing (a+i) (by omega)

theorem end_contradiction (E : EndOverlap W h) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) : False := by
  have total := E.full_count (U:=W.piece) (fun _ _=>Subset.rfl) E.shared.1 E.shared.2
  rw [sum_piece_card W le_rfl] at total
  change W.total.card+1=_ at total
  have all (a) (pos : 0<a) (hi : a≤W.total.card) := claim2_12 E un pos hi
    (claim2_13 W.half_pos pos (by omega))
  have inside : W.total⊆H := biUnion_subset.mpr (fun i hi=>(W.legal i (mem_Ico.mp hi).2).inside)
  have small : W.total.card<k := by
    by_contra! big
    obtain ⟨_,B,sub,cc,span⟩ := all k hk big
    exact span.not_gt (free B (sub.trans inside) cc)
  have len := E.length
  have positive : 0<W.total.card := card_pos.mpr ⟨h,batch_mem le_rfl (by omega) E.shared.1⟩
  have strict := E.strict_span (U:=W.piece) un (fun _ _=>Subset.rfl) (fun i _=>(W.run i).main_sub)
    (fun i iz=>(W.legal i iz).all_growth.span (un.mono (W.legal i iz).inside)) E.shared.1 E.shared.2
  have rem := remSize_spec hk positive
  exact clean _ inside ⟨positive,small,strict,all _ rem.1 rem.2.1⟩

/-- Corollary 2.14. Shorten a walk to a closest intersecting pair of
distinct labels. The previous claims rule out the resulting end overlap. -/
theorem corollary2_14 (W : DiamondWalk H t z) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    ∀i j,i<j → j<z → Disjoint (W.piece i) (W.piece j) := by
  intro i j ij jz
  by_contra bad
  let hit (n : ℕ) := ∃a b,a<b ∧ b<z ∧ b-a=n ∧ ¬Disjoint (W.piece a) (W.piece b)
  have has : ∃n,hit n := ⟨j-i,i,j,ij,jz,rfl,bad⟩
  let m := Nat.find has
  obtain ⟨a,b,ab,bz,diff,inter⟩ := (Nat.find_spec has : hit m)
  have bound : a+(m+1)≤z := by omega
  let Q := W.window a (m+1) bound
  have eval (i : ℕ) : Q.piece i=W.piece (a+i) := rfl
  have first : Q.piece 0=W.piece a := by rw [eval,Nat.add_zero]
  have last : Q.piece (m+1-1)=W.piece b := by rw [eval,show a+(m+1-1)=b by omega]
  have size := (claim2_10 (W.legal a (ab.trans bz)) (W.legal b bz) (W.different _ _ ab bz) un hk free clean).1
  have non := Finset.not_disjoint_iff_nonempty_inter.mp inter
  have pos := card_pos.mpr non
  change (W.piece a∩W.piece b).card≤1 at size
  obtain ⟨e,eq⟩ := card_eq_one.mp (show (W.piece a∩W.piece b).card=1 by omega)
  have exceptional : EndOverlap Q e := by
    refine ⟨by omega,by rw [first,last,eq],?_⟩
    intro u v uv vc other
    by_contra fail
    have otherHit : hit (v-u) := ⟨a+u,a+v,by omega,by omega,by omega,by simpa only [← eval] using fail⟩
    have shortest : m≤v-u := Nat.find_min' has otherHit
    omega
  exact end_contradiction exceptional un hk free clean

end
end BrownErdosSos.EvenUpper
