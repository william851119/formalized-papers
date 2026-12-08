import EdgeInducibility.Counts
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

def blowup (G : SimpleGraph V) (w : V→ℕ) : SimpleGraph (Σ v, Fin (w v)) :=
  G.comap Sigma.fst

def edgeWeight (w : V→ℕ) : Sym2 V→ℕ := Sym2.lift ⟨fun x y=>w x*w y,fun _ _=>Nat.mul_comm _ _⟩

@[simp] theorem edgeWeight_mk (w : V→ℕ) (u v : V) : edgeWeight w s(u,v)=w u*w v := rfl

private def blowupDarts (G : SimpleGraph V) (w : V→ℕ) :
    (blowup G w).Dart ≃ Σ e : G.Dart, Fin (w e.fst) × Fin (w e.snd) where
  toFun e := ⟨⟨(e.fst.1,e.snd.1),e.adj⟩,e.fst.2,e.snd.2⟩
  invFun z := ⟨(⟨z.1.fst,z.2.1⟩,⟨z.1.snd,z.2.2⟩),z.1.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each original edge yields a complete bipartite graph between its two clusters. -/
theorem blowup_edges [Fintype V] (G : SimpleGraph V) (w : V→ℕ) :
    (blowup G w).edgeFinset.card=∑ e∈G.edgeFinset,edgeWeight w e := by
  have darts := Fintype.card_congr (blowupDarts G w)
  rw [dart_card_eq_twice_card_edges,Fintype.card_sigma] at darts
  simp only [Fintype.card_prod,Fintype.card_fin] at darts
  have fiber : ∑ d : G.Dart, edgeWeight w d.edge =
      ∑ e∈G.edgeFinset,2*edgeWeight w e := by
    rw [←sum_fiberwise_of_maps_to (fun (d : G.Dart) (_ : d∈univ)=>G.mem_edgeFinset.mpr d.edge_mem)
      (fun d=>edgeWeight w d.edge)]
    apply sum_congr rfl
    intro e he
    calc
      _ = ∑ d : G.Dart with d.edge=e,edgeWeight w e := by
        apply sum_congr rfl
        intro d h
        rw [(mem_filter.mp h).2]
      _ = _ := by rw [sum_const,G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he),nsmul_eq_mul]; rfl
  change (∑ d : G.Dart,w d.fst*w d.snd)=_ at fiber
  rw [←Finset.mul_sum] at fiber
  omega

end
end EdgeInducibility
