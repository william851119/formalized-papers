import ConvexHoles.HexagonRunInduction

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

local instance (priority := 2100) : DecidableEq Pt := Classical.decEq _

private theorem failing_run_last {β : ℕ} [NeZero β] (S : Fin β → Finset Pt) (i : Fin β) (t : ℕ)
    (large : t+3<(sectorRun S i (t+2)).card) (endCap : (S (i+((t+1:ℕ):Fin β))).card≤2)
    (frontBound : (sectorRun S i (t+1)).card≤t+2) (rest : (sectorRun S i t).card≤t+1) :
    (S (i+((t+1:ℕ):Fin β))).card=2 ∧
      Disjoint (S (i+(t:Fin β))) (S (i+((t+1:ℕ):Fin β))) ∧ (S (i+(t:Fin β))).Nonempty := by
  have back (k : ℕ) : sectorRun S i (k+1)=sectorRun S i k ∪ S (i+(k:Fin β)) := by
    rw [run_add,run_one]
  rw [back] at large
  have h := card_union_le (sectorRun S i (t+1)) (S (i+((t+1:ℕ):Fin β)))
  have dis := card_union_eq_card_add_card.mp (show
    (sectorRun S i (t+1) ∪ S (i+((t+1:ℕ):Fin β))).card
      =(sectorRun S i (t+1)).card+(S (i+((t+1:ℕ):Fin β))).card by omega)
  have sub : S (i+(t:Fin β))⊆sectorRun S i (t+1) := back t ▸ subset_union_right
  refine ⟨by omega,dis.mono_left sub,card_pos.mp ?_⟩
  have pen := card_union_le (sectorRun S i t) (S (i+(t:Fin β)))
  rw [←back] at pen
  omega

/-- The sector induction in Valtr's Lemma 2. Every failed proper run
would have two disjoint outer vertices at each end and an occupied
neighbour beside each. The geometric replacement then contradicts the
choice of the outer polygon. -/
theorem run_bound_from_ends {β : ℕ} [NeZero β] (S : Fin β → Finset Pt)
    (occupied : Fin β → Prop) {V A : Finset Pt} (av : A⊆V) (cv : ConvexPosition A)
    (non : A.Nonempty) (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
      (Valtr.extra V A).card≤(Valtr.extra V Z).card) (sub : ∀i,S i⊆A)
    (base : ∀i,occupied i → (S i).card≤2)
    (chain : ∀i t,t+2<β → (∀k<t+2,occupied (i+(k:Fin β))) →
      (S i).card=2 → Disjoint (S i) (S (i+1)) → (S (i+1)).Nonempty →
      (S (i+((t+1:ℕ):Fin β))).card=2 → Disjoint (S (i+(t:Fin β))) (S (i+((t+1:ℕ):Fin β))) →
      (S (i+(t:Fin β))).Nonempty → ∃H : Finset Pt,H.card=t+2+2 ∧ H⊆V ∧
      (H:Set Pt)⊆convexHull ℝ (A:Set Pt) ∧ Disjoint A H ∧ ConvexPosition ((A \ sectorRun S i (t+2))∪H)) :
    ∀i n,n<β → (∀k<n,occupied (i+(k:Fin β))) → (sectorRun S i n).card≤n+1 := by
  intro i n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    intro short occ
    cases n with
    | zero => simp [sectorRun]
    | succ n =>
      cases n with
      | zero => simpa [run_one] using base i (by simpa using occ 0 (by omega))
      | succ t =>
        change t+2<β at short
        change ∀k<t+2,occupied (i+(k:Fin β)) at occ
        have hcap := base i (by simpa using occ 0 (by omega))
        have subrun (k r : ℕ) (small : r<t+2) (endpt : k+r≤t+2) :
            (sectorRun S (i+(k:Fin β)) r).card≤r+1 := by
          apply ih r small _ (by omega)
          intro a less
          simpa only [Nat.cast_add,add_assoc] using occ (k+a) (by omega)
        have tail := subrun 1 (t+1) (by omega) (by omega)
        have tail2 := subrun 2 t (by omega) (by omega)
        simp only [Nat.cast_one] at tail
        have tail2' : (sectorRun S ((i+1)+1) t).card≤t+1 := by
          simpa only [add_assoc,←Nat.cast_one (R:=Fin β),←Nat.cast_add] using tail2
        have frontBound := subrun 0 (t+1) (by omega) (by omega)
        have prefix2 := subrun 0 t (by omega) (by omega)
        simp only [Nat.cast_zero,add_zero] at frontBound prefix2
        by_contra! large
        change t+3<(sectorRun S i (t+2)).card at large
        obtain ⟨first,disjoint,next⟩ := failing_run_first S i t large hcap tail tail2'
        have first_sub : S (i+1)⊆sectorRun S (i+1) (t+1) := by
          rw [Nat.add_comm t 1,run_add,run_one]
          exact subset_union_left
        obtain ⟨last,lastDis,penult⟩ := failing_run_last S i t large (base _ (occ (t+1) (by omega))) frontBound prefix2
        obtain ⟨H,len,hv,ha,dis,trial⟩ := chain i t short occ first (disjoint.mono_right first_sub) next last lastDis penult
        have runA : sectorRun S i (t+2)⊆A := by
          intro x hx
          obtain ⟨k,_,hit⟩ := mem_biUnion.mp hx
          exact sub _ hit
        apply run_replacement av cv non minimal (t:=t+2) runA _ len hv ha dis trial
        have count := card_union_le (sectorRun S i (t+1)) (S (i+((t+1:ℕ):Fin β)))
        have split : sectorRun S i (t+2)=sectorRun S i (t+1) ∪ S (i+((t+1:ℕ):Fin β)) := by
          rw [show t+2=t+1+1 by omega,run_add,run_one]
        rw [split]
        omega

end
end ConvexHoles.Hexagon
