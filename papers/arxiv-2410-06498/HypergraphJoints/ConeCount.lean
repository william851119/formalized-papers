import HypergraphJoints.ConeEstimates
import HypergraphJoints.ConeEmbeddings

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {H : Finset (Finset (Fin d))}

/-- An isolated vertex makes the covering constraints infeasible. -/
theorem cover_exists_iff : (∃ w,Cover H w) ↔ NoIsolates H := by
  constructor
  · rintro ⟨w,hw⟩ j
    by_contra! absent
    have row := hw.cover j
    simp [fun e : H=>absent e.val e.property] at row
    linarith
  · intro ni
    obtain ⟨⟨w,hw,_⟩,_⟩:=optimal_weights H ni
    exact ⟨w,hw⟩

/-- Friedgut–Kahn with the labeled convention. The same bounds apply
when isomorphic copies on a fixed support are identified. -/
theorem copy_estimates (simple : SimpleBound) (noiso : NoIsolates H) (hd : 0<d) :
    ∃c C:ℝ, 0<c ∧ 0<C ∧
      (∀(V : Type) [Fintype V] (G : Finset (Finset V)),
        ((embeddings H G).card:ℝ)≤C*(G.card:ℝ)^(rho H)) ∧
      ∀n≥H.card, ∃(V : Type) (inst : Fintype V) (G : Finset (Finset V)),
        G.card=n ∧ c*(n:ℝ)^(rho H)≤(@supports d V inst H 0 G).card := by
  obtain ⟨C,hC,upper⟩:=upper_of_simpleBound simple noiso hd
  obtain ⟨c,hc,lower⟩:=friedgut_kahn_lower noiso hd
  refine ⟨c,C*d.factorial,hc,mul_pos hC (Nat.cast_pos.mpr (Nat.factorial_pos _)),?_,?_⟩
  · intro V _ G
    calc
      _ ≤ ((supports H 0 G).card:ℝ)*d.factorial := by exact_mod_cast (embedding_counts H G).2
      _ ≤ (maximum H 0 G.card:ℝ)*d.factorial := by gcongr; exact le_maximum noiso hd 0 G
      _ ≤ (C*(G.card:ℝ)^(rho H))*d.factorial :=
        mul_le_mul_of_nonneg_right (upper 0 G.card) (Nat.cast_nonneg _)
      _ = _ := by ring
  · intro n hn
    obtain ⟨V,inst,G,size,eq⟩:=(maximum_spec noiso hd 0 n).1
    exact ⟨V,inst,G,size,eq ▸ lower n hn⟩

end
end HypergraphJoints.Cone
