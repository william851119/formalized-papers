import NearlyEven.CompletionGraph
import NearlyEven.InstanceMass
import NearlyEven.Reserve

namespace NearlyEven.Completion
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ} (J : Instance V p n)

def patched (ω : Coord V→Bit) (H : SimpleGraph V) (B : Finset V) : Coord V→Bit :=
  Sum.elim (encode H) (fun w=>if w∈B then 0 else ω (.inr w))

theorem patched_graph (ω : Coord V→Bit) (H : SimpleGraph V) (B : Finset V)
    (old : ∀u∈J.X,∀v∈J.X,H.Adj u v ↔ J.base.Adj u v) :
    J.graph (patched ω H B)=H := by
  ext u v
  change (if u∈J.X ∧ v∈J.X then J.base.Adj u v else (decode (encode H)).Adj u v) ↔ _
  rw [show decode (encode H)=H from (edgeCoordinates V).right_inv H]
  split
  · exact (old u ‹_∧_›.1 v ‹_∧_›.2).symm
  · rfl

private theorem agrees_labels {A B : Finset V} (xb : Disjoint J.X B) (ab : Disjoint A B)
    {U : Finset V} (ux : U⊆J.X) (ω : Coord V→Bit) {H : SimpleGraph V}
    (graph : J.graph (patched ω H B)=H)
    (same : ∀u∉B,∀v∉B,H.Adj u v ↔ (J.graph ω).Adj u v) :
    ∀w∈U∪A,J.labels ω U w=J.labels (patched ω H B) U w := by
  intro w hw
  have wb : w∉B := (mem_union.mp hw).elim (fun h=>disjoint_left.mp xb (ux h)) (fun h=>disjoint_left.mp ab h)
  simp only [Instance.labels,graph]
  by_cases wu : w∈U
  · simp [wu]
  · simp only [if_neg wu,labelAfter,patched,Sum.elim_inr,if_neg wb]
    congr 1
    exact sum_congr rfl (fun v hv=>by simp [edgeBit,same w wb v (disjoint_left.mp xb (mem_sdiff.mp hv).1)])

private theorem labels_reserved {A B U R : Finset V} {mate : V→V} {z : V}
    (aIn : A⊆J.B) (bIn : B⊆J.B) (uIn : U⊆J.X) (rIn : R⊆A)
    (ω : Coord V→Bit) (D : Gadget (attach (J.graph ω) A B mate z) A B mate z)
    (graph : J.graph (patched ω (attach (J.graph ω) A B mate z) B)=attach (J.graph ω) A B mate z)
    {final} (run : Run (attach (J.graph ω) A B mate z) (U∪A)
      (J.labels (patched ω (attach (J.graph ω) A B mate z) B) U) R final) :
    ∀w∈B,final w=labelAfter (attach (J.graph ω) A B mate z) (fun _=>0) (A\R) w := by
  let H := attach (J.graph ω) A B mate z
  intro w wb
  have wx : w∉J.X := fun h=>disjoint_left.mp J.disjoint h (bIn wb)
  have dis : Disjoint U A := J.disjoint.mono uIn aIn
  have diff : (U∪A)\R=U∪(A\R) := by
    ext v
    simp only [mem_union,mem_sdiff]
    have off (hu : v∈U) : v∉R := fun hr=>disjoint_left.mp dis hu (rIn hr)
    tauto
  have off {v} (vx : v∈J.X) : edgeBit H w v=0 := by
    have absent := disjoint_left.mp J.disjoint vx
    simp [H,edgeBit,attach_external D.center D.matched wb (fun h=>absent (aIn h)) (fun h=>absent (bIn h))]
  have sumU : (∑v∈U,edgeBit H w v)=0 := sum_eq_zero (fun v hv=>off (uIn hv))
  have sumX : (∑v∈J.X\U,edgeBit H w v)=0 := sum_eq_zero (fun v hv=>off (mem_sdiff.mp hv).1)
  have initial : J.labels (patched ω H B) U w=0 := by
    simp only [Instance.labels,if_neg (fun h=>wx (uIn h)),labelAfter,patched,Sum.elim_inr,if_pos wb,zero_add]
    change (∑v∈J.X\U,edgeBit (J.graph (patched ω H B)) w v)=0
    rw [graph]; exact sumX
  rw [run.labels,diff]
  change J.labels (patched ω H B) U w + ∑v∈U∪(A\R),edgeBit H w v = _
  rw [initial,sum_union (dis.mono_right sdiff_subset),sumU]
  simp [labelAfter,H]

theorem good_tape_of_scans {A : Finset V} (aIn : A⊆J.B) (room : A.card<(J.B\A).card)
    (ω : Coord V→Bit) (runs : ∀U∈J.F,∃ R⊆A,∃ final,Run (J.graph ω) (U∪A) (J.labels ω U) R final) :
    ∃ τ : Coord V→Bit,¬J.fails τ := by
  let B := J.B\A
  have bIn : B⊆J.B := sdiff_subset
  have ab : Disjoint A B := disjoint_left.mpr (fun _ ha hb=>(mem_sdiff.mp hb).2 ha)
  have xb : Disjoint J.X B := J.disjoint.mono_right bIn
  obtain ⟨z,hz,mate,matched,inj,nz⟩ := exists_matching (A:=A) (B:=B) room
  let H := attach (J.graph ω) A B mate z
  have gadget : Gadget H A B mate z := attach_gadget _ ab hz matched inj nz
  let τ := patched ω H B
  have graph : J.graph τ=H := patched_graph J ω H B (fun u hu v hv=>by
    rw [attach_old _ A B mate z (disjoint_left.mp xb hu) (disjoint_left.mp xb hv)]
    simp [Instance.graph,hu,hv])
  refine ⟨τ,?_⟩
  rintro ⟨U,hU,even,failed⟩
  have ux := J.subsets U hU
  obtain ⟨R,rIn,final,run⟩ := runs U hU
  have sb : Disjoint (U∪A) B := disjoint_union_left.mpr ⟨xb.mono_left ux,ab⟩
  obtain ⟨out,transferred,_⟩ := run.congr_graph (H:=H)
    (fun u hu v hv=>(attach_old _ _ _ _ _ (disjoint_left.mp sb hu) (disjoint_left.mp sb hv)).symm)
    (agrees_labels J xb ab ux ω graph (fun _ hu _ hv=>attach_old _ _ _ _ _ hu hv))
  have all : (U∪A)∪B=U∪J.B := by rw [union_assoc]; congr 1; exact union_sdiff_of_subset aIn
  have first := transferred.reserve sb
  rw [all] at first
  rw [graph] at even failed
  apply failed
  apply first.finished
  have lv := labels_reserved J aIn bIn ux rIn ω gadget graph transferred
  exact claim2_8 gadget R rIn out (fun x hx=>(lv _ (matched x hx)).trans (gadget.labels_left R x hx))
    (fun w hw a b=>(lv w hw).trans (gadget.labels_isolated R hw a b)) (first.parity.symm.trans even)

end
end NearlyEven.Completion
