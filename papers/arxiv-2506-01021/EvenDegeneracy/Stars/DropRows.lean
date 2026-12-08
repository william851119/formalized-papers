import EvenDegeneracy.Stars.SideObservation
import EvenDegeneracy.Random.BipartiteTheorem

namespace EvenDegeneracy.Stars.Side
open Finset Random CliquePowers.Entropy Filter
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ} (D : Side V s N) (η : ℕ)

omit [Fintype V] in
theorem window_sizes (le : η≤N) : (D.early η).card=η ∧ (D.late η).card=η := by
  have before (m : ℕ) (bound : m≤N) : (univ.filter (fun i : Fin N=>i.val<m)).card=m := by
    calc
      _ = (range m).card := by
        apply Finset.card_bij' (fun (i : Fin N) _=>i.val) (fun j hj=>(⟨j,(mem_range.mp hj).trans_le bound⟩ : Fin N))
          <;> simp_all
      _ = _ := card_range m
  have e := before η le
  have l : (univ.filter (fun i : Fin N=>N-η ≤ i.val)).card=η := by
    have eq : univ.filter (fun i : Fin N=>N-η ≤ i.val)=(univ.filter (fun i : Fin N=>i.val<N-η))ᶜ := by
      ext i; simp
    rw [eq,card_compl,Fintype.card_fin]
    rw [before (N-η) (Nat.sub_le ..)]; omega
  simpa [early,late] using And.intro e l

def selected {Z : Type*} (p : ℝ) (hp : 0<p) (hq : p<1) (f : (Pair V→Bit)→Z) (x : Pair V→Bit) :=
  push (atValue (edgeLaw V p hp hq) f x (edgeLaw_positive p hp hq x)) D.residualGraph

/-- Claim 5.16, once the bipartite degree law on Σ₁ is ε-close to its fixed-parity law. -/
theorem claim5_16 {p ε : ℝ} (hp : 0<p) (hq : p<1) (small : ε<1/2)
    (sep : 2*η≤N) (ep : (D.early η).Nonempty) (tp : (D.leftOutside η).Nonempty)
    (fixed : FixParityUniform ε (Bipartite.rectangleLaw (D.early η) (D.leftOutside η) p hp.le hq.le) 0)
    (x : Pair V→Bit) :
    Close (2*ε) (D.selected p hp hq (D.finalInfo η) x) (D.selected p hp hq (D.middleInfo η) x) := by
  obtain ⟨a,ha⟩ := ep
  obtain ⟨b,hb⟩ := tp
  have law := rectangle_law (D.disjoint_early_left η) (D.firstRows η)
    (fun v=>(D.sigma1_rows η ⟨b,hb⟩ v).2) (fun u=>(D.sigma1_rows η u ⟨a,ha⟩).1) p hp.le hq.le
  have d := (D.residual_disjoint η sep).1.mono_right
    (internal_mono (subset_union_left (s₁:=D.kept) (s₂:=D.late η)))
  apply remove_rectangle hp hq small (D.sigma1 η) (D.firstRows η) _ (D.middleInfo η) D.residualGraph
    (D.middle_outside η sep) (D.residual_outside d) (D.known_first η sep) x
  exact law.symm ▸ fixed

/-- Claim 5.18 applies the fixed-parity lemma a second time, to Σ₂. -/
theorem claim5_18 {p ε : ℝ} (hp : 0<p) (hq : p<1) (small : ε<1/2)
    (sep : 2*η≤N) (ep : (D.late η).Nonempty) (tp : (D.rightOutside η).Nonempty)
    (fixed : FixParityUniform ε (Bipartite.rectangleLaw (D.late η) (D.rightOutside η) p hp.le hq.le) 0)
    (x : Pair V→Bit) :
    Close (2*ε) (D.selected p hp hq (D.middleInfo η) x) (D.selected p hp hq (D.baseInfo η) x) := by
  obtain ⟨a,ha⟩ := ep
  obtain ⟨b,hb⟩ := tp
  have law := rectangle_law (D.disjoint_late_right η) (D.secondRows η)
    (fun v=>(D.sigma2_rows η ⟨b,hb⟩ v).2) (fun u=>(D.sigma2_rows η u ⟨a,ha⟩).1) p hp.le hq.le
  have d := (D.residual_disjoint η sep).2
  apply remove_rectangle hp hq small (D.sigma2 η) (D.secondRows η) _ (D.baseInfo η) D.residualGraph
    (D.base_outside η (D.sigma2_sub η) d) (D.residual_outside d) (D.known_second η) x
  exact law.symm ▸ fixed

end
end EvenDegeneracy.Stars.Side
