import ConvexHoles.HexagonSectorRuns
import ConvexHoles.HexagonMinimal

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

local instance (priority := 2100) : DecidableEq Pt := Classical.decEq _

/-- In a failed run of length t+2, its first sector contains two
vertices, neither in the remaining run. The next sector contains a
vertex of its own. -/
theorem failing_run_first {β : ℕ} [NeZero β] (S : Fin β → Finset Pt) (i : Fin β) (t : ℕ)
    (large : t+3<(sectorRun S i (t+2)).card) (head : (S i).card≤2)
    (tail : (sectorRun S (i+1) (t+1)).card≤t+2) (rest : (sectorRun S ((i+1)+1) t).card≤t+1) :
    (S i).card=2 ∧ Disjoint (S i) (sectorRun S (i+1) (t+1)) ∧ (S (i+1)).Nonempty := by
  have first (j : Fin β) (n : ℕ) : sectorRun S j (n+1)=S j ∪ sectorRun S (j+1) n := by
    rw [Nat.add_comm n 1,run_add,run_one,Nat.cast_one]
  rw [first] at large
  have h := card_union_le (S i) (sectorRun S (i+1) (t+1))
  refine ⟨by omega,card_union_eq_card_add_card.mp (by omega),?_⟩
  apply card_pos.mp
  have second := card_union_le (S (i+1)) (sectorRun S ((i+1)+1) t)
  rw [←first] at second
  omega

/-- Replacing all vertices in a run by a disjoint convex chain of t+2
inner vertices contradicts the minimal outer polygon whenever the run
has at most t+2 vertices. -/
theorem run_replacement {V A R H : Finset Pt} {t : ℕ} (av : A⊆V) (cv : ConvexPosition A)
    (non : A.Nonempty) (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
      (Valtr.extra V A).card≤(Valtr.extra V Z).card)
    (ra : R⊆A) (size : R.card≤t+2) (length : H.card=t+2) (hv : H⊆V)
    (inA : (H:Set Pt)⊆convexHull ℝ (A:Set Pt)) (dis : Disjoint A H)
    (chain : ConvexPosition ((A \ R)∪H)) : False := by
  let Z := (A \ R)∪H
  have hra : (A \ R)⊆A := sdiff_subset
  have small := strict_replacement av cv non minimal (union_subset (hra.trans av) hv)
    (show (Z:Set Pt)⊆convexHull ℝ (A:Set Pt) from fun x hx =>
      (mem_union.mp hx).elim (fun h => subset_convexHull ℝ _ (hra h)) (fun h => inA h)) ?_ chain
  · have count := card_union_of_disjoint (dis.mono_left hra)
    rw [card_sdiff_of_subset ra,length] at count
    have := card_le_card ra
    omega
  · obtain ⟨x,hit⟩ := card_pos.mp (show 0<H.card by omega)
    exact ⟨x,mem_union_right _ hit,fun xa => Finset.disjoint_left.mp dis xa hit⟩

/-- The counting induction in Valtr's Lemma 2. If both end sectors
contribute two vertices missed by the shortened run, the geometric step
supplies the replacement chain between its two boundary vertices. -/
theorem run_bound_of_replacement {β : ℕ} [NeZero β] (S : Fin β → Finset Pt)
    (occupied : Fin β → Prop) {V A : Finset Pt} (av : A⊆V) (cv : ConvexPosition A)
    (non : A.Nonempty) (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z →
      (Valtr.extra V A).card≤(Valtr.extra V Z).card) (sub : ∀i,S i⊆A)
    (base : ∀i,occupied i → (S i).card≤2)
    (chain : ∀i n,2≤n → n<β → (∀k<n,occupied (i+(k:Fin β))) →
      2≤(S i \ sectorRun S (i+1) (n-1)).card →
      2≤(S (i+((n-1:ℕ):Fin β)) \ sectorRun S i (n-1)).card →
      ∃H : Finset Pt,H.card=n+2 ∧ H⊆V ∧ (H:Set Pt)⊆convexHull ℝ (A:Set Pt) ∧
        Disjoint A H ∧ ConvexPosition ((A \ sectorRun S i n)∪H)) :
    ∀i n,n<β → (∀k<n,occupied (i+(k:Fin β))) → (sectorRun S i n).card≤n+1 := by
  intro i n
  induction n generalizing i with
  | zero => simp [sectorRun]
  | succ n ih =>
    intro short occ
    have head := base i (by simpa using occ 0 (Nat.zero_lt_succ n))
    by_cases zero : n=0
    · subst n; simpa [run_one] using head
    have left := ih (i:=i+1) (by omega) (fun k hk => by
      simpa [Nat.cast_add,add_assoc,add_comm,add_left_comm] using occ (k+1) (by omega))
    have right := ih (i:=i) (by omega) (fun k hk => occ k (by omega))
    let R := sectorRun S i (n+1)
    have front : R=S i ∪ sectorRun S (i+1) n := by
      rw [show R=sectorRun S i (1+n) by simp [R,Nat.add_comm],run_add,run_one,Nat.cast_one]
    have back : R=S (i+(n:Fin β)) ∪ sectorRun S i n := by
      rw [show R=sectorRun S i (n+1) from rfl,run_add,run_one,union_comm]
    have count (X Y : Finset Pt) : (X∪Y).card=(X \ Y).card+Y.card := by
      rw [←card_union_of_disjoint (Finset.sdiff_disjoint : Disjoint (X \ Y) Y),sdiff_union_self_eq_union]
    by_contra! many
    change n+1+1<R.card at many
    have f := congrArg card front
    have b := congrArg card back
    rw [count] at f b
    have cap := card_le_card (sdiff_subset : S i \ sectorRun S (i+1) n⊆S i)
    obtain ⟨H,len,hv,inside,dis,trial⟩ := chain i (n+1) (by omega) short occ (by simpa using (show
      2≤(S i \ sectorRun S (i+1) n).card by omega)) (by simpa using (show
      2≤(S (i+(n:Fin β)) \ sectorRun S i n).card by omega))
    apply run_replacement av cv non minimal (t:=n+1) (R:=R) _ (by omega) len hv inside dis trial
    intro x hx
    obtain ⟨k,_,hit⟩ := mem_biUnion.mp hx
    exact sub _ hit

end
end ConvexHoles.Hexagon
