import BrownErdosSos.WalkOverlap

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {d t z g : ℕ} {h : Finset V}
variable {W : DiamondWalk H t z}

private theorem full_selection (E : EndOverlap W h) (un : Uniform H (d+t))
    (U : Selection W d 0 z g) (first : h∈U.family 0) (last : h∈U.family (z-1))
    (pos : 0<g) (hi : g≤W.total.card) : Realizes W.total d t g := by
  let B := batch U.family 0 z
  have sub := batch_in W le_rfl U.sub
  have common := E.full_count (fun i iz=>U.sub i (Nat.zero_le _) iz) first last
  rw [U.sum] at common
  have span := E.strict_span un (fun i iz=>U.sub i (Nat.zero_le _) iz)
    (fun i iz=>U.main i (Nat.zero_le _) iz) (fun i iz=>U.tight i (Nat.zero_le _) iz) first last
  have chain : Chain t B W.total := by
    apply Chain.attach_many sub
    intro e mem fresh
    obtain ⟨i,hi,ei⟩ := mem_biUnion.mp mem
    obtain ⟨_,iz⟩ := mem_Ico.mp hi
    have main := (U.main i (Nat.zero_le _) iz).trans (batch_mem (a:=0) (b:=z) (Nat.zero_le _) iz)
    rcases mem_union.mp ei with em|side
    · exact (fresh (main em)).elim
    · exact ((W.legal i iz).side_meet side).trans (card_le_card (inter_subset_inter_left (vertices_mono main)))
  have inside : W.total⊆H := biUnion_subset.mpr (fun i hi=>(W.legal i (mem_Ico.mp hi).2).inside)
  exact chain.realizes (un.mono inside) span.le pos (by change (batch U.family 0 z).card≤g; omega) hi

private theorem interval_with_overlap (E : EndOverlap W h) (un : Uniform H (d+t))
    (pos : 0<g) (hi : g≤W.total.card) (fit : FitsInterval W.half z g) :
    Realizes W.total d t g := by
  obtain ⟨a,b,ab,bz,lo,cap⟩ := fit
  obtain ⟨U⟩ := select_interval W un bz lo cap
  by_cases proper : 0<a ∨ b<z
  · exact selection_realizes W U ab bz pos (fun i j ai ij jb=>(E.interval_disjoint bz proper i j ai ij jb).mono
      (U.sub i ai (by omega)) (U.sub j (by omega) jb))
  have a0 : a=0 := by omega
  have bZ : b=z := by omega
  subst a; subst b
  by_cases repeated : h∈U.family 0 ∧ h∈U.family (z-1)
  · exact full_selection E un U repeated.1 repeated.2 pos hi
  apply selection_realizes W U ab le_rfl pos
  intro i j _ ij jz; apply disjoint_left.mpr
  intro x xi xj
  obtain ⟨rfl,rfl,rfl⟩ := E.cross (fun i iz=>U.sub i (Nat.zero_le _) iz) ij jz xi xj
  exact repeated ⟨xi,xj⟩

private theorem across_gap (E : EndOverlap W h) (un : Uniform H (d+t))
    {a b : ℕ} (az : 1≤a) (ab : a≤b) (bz : b<z) (pos : 0<g)
    (target : g+1=2*segment W.half 0 a+2*segment W.half b z) :
    Realizes W.total d t g := by
  let A := batch W.piece 0 a
  let B := batch W.piece b z
  have full := E.end_count (fun _ _=>Subset.rfl) az ab bz E.shared.1 E.shared.2
  rw [sum_piece_card W (show a≤z by omega),sum_piece_card W le_rfl,← target] at full
  have size : (A∪B).card=g := Nat.succ.inj full
  have pieceSpan (i) (hi : i<z) := (W.legal i hi).all_growth.span (un.mono (W.legal i hi).inside)
  have va := batch_cap W az (show a≤z by omega) (U:=W.piece) (fun i _ _=>(W.run i).main_sub)
    (fun i _ ia=>pieceSpan i (by omega))
  have vb := batch_cap W bz le_rfl (U:=W.piece) (fun i _ _=>(W.run i).main_sub)
    (fun i _ iz=>pieceSpan i iz)
  have inA : h∈A := batch_mem le_rfl az E.shared.1
  have inB : h∈B := batch_mem (by omega) (by omega) E.shared.2
  have overlap := card_le_card (subset_inter (edge_subset_vertices inA) (edge_subset_vertices inB))
  rw [un _ ((W.legal 0 (by omega)).inside E.shared.1)] at overlap
  have balance := card_union_add_card_inter (vertices A) (vertices B)
  have sum := E.end_count (fun _ _=>Subset.rfl) az ab bz E.shared.1 E.shared.2
  change (A∪B).card+1=_ at sum
  have scalar := congrArg (d*·) sum
  rw [size,Nat.mul_add,Nat.mul_one,Nat.mul_add] at scalar
  have aH : A⊆W.total := batch_in W (by omega) (fun _ _ _=>Subset.rfl)
  have bH : B⊆W.total := batch_in W le_rfl (fun _ _ _=>Subset.rfl)
  refine ⟨pos,A∪B,union_subset aH bH,size,?_⟩
  change (vertices A).card≤_ at va
  change (vertices B).card≤_ at vb
  rw [vertices_union]
  omega

/-- Claim 2.12, including the full-interval case in which a repeated
edge requires adding one unused auxiliary edge. -/
theorem claim2_12 (E : EndOverlap W h) (un : Uniform H (d+t)) (pos : 0<g)
    (hi : g≤W.total.card) (forms : Alternatives W.half z g) : Realizes W.total d t g := by
  rcases forms with ⟨i,iz,cap⟩|fit|ends|⟨a,b,az,ab,bz,size⟩
  · exact single_realizes W un iz pos cap
  · exact interval_with_overlap E un pos hi fit
  · have len := E.length
    have balance := card_union_add_card_inter (W.piece 0) (W.piece (z-1))
    rw [E.common,card_singleton,W.piece_card 0 (by omega),W.piece_card (z-1) (by omega)] at balance
    have non : (W.piece 0∩W.piece (z-1)).Nonempty := ⟨h,mem_inter.mpr E.shared⟩
    exact realize_mono (union_subset (batch_mem le_rfl (by omega)) (batch_mem (Nat.zero_le _) (by omega)))
      (overlap_sizes (W.legal 0 (by omega)) (W.legal (z-1) (by omega)) un non pos (by change g≤(W.piece 0∪W.piece (z-1)).card; omega))
  · exact across_gap E un az ab bz pos size

end
end BrownErdosSos.EvenUpper
