import CliquePowers.Ordered
import KKEntropy.Sample

namespace KKEntropy.Higher
open Finset Real
open scoped Classical
noncomputable section

/-- In Question 3.3 only the values on (d−1)-sets are inspected. -/
abbrev Coloring (V : Type*) (d : ℕ) := Finset V → Option (Fin d)

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

def edges (C : Coloring V d) (i : Fin d) : Finset (Finset V) :=
  (univ.powersetCard (d-1)).filter fun e => C e=some i

def cliques (C : Coloring V d) : Finset (Finset V) :=
  (univ.powersetCard d).filter fun S => ∀ i : Fin d, ∃ x∈S, C (S.erase x)=some i

omit [DecidableEq V] in
@[simp] theorem mem_edges (C : Coloring V d) (i : Fin d) (e : Finset V) :
    e∈edges C i ↔ e.card=d-1 ∧ C e=some i := by simp [edges]

@[simp] theorem mem_cliques (C : Coloring V d) (S : Finset V) :
    S∈cliques C ↔ S.card=d ∧ ∀ i : Fin d, ∃ x∈S, C (S.erase x)=some i := by simp [cliques]

theorem cliques_uniform (C : Coloring V d) : CliquePowers.Uniform (cliques C) d :=
  fun S hS => (mem_cliques C S).mp hS |>.1

private theorem label_exists (C : Coloring V d) {S : Finset V} (hS : S∈cliques C) (i : Fin d) :
    ∃ x : S, C (S.erase x.val)=some i := by
  obtain ⟨x,hx,hc⟩ := (mem_cliques C S).mp hS |>.2 i
  exact ⟨⟨x,hx⟩,hc⟩

/-- Omitting the vertex with label i gives the unique face of color i. -/
def labels (C : Coloring V d) {S : Finset V} (hS : S∈cliques C) : Fin d ≃ S := by
  let f (i : Fin d) := (label_exists C hS i).choose
  have hc (i : Fin d) : C (S.erase (f i).val)=some i := (label_exists C hS i).choose_spec
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨fun i j eq => Option.some.inj ((hc i).symm.trans (eq ▸ hc j)),?_⟩
  simp [cliques_uniform C S hS]

theorem labels_color (C : Coloring V d) {S : Finset V} (hS : S∈cliques C) (i : Fin d) :
    C (S.erase ((labels C hS) i).val) = some i := by
  exact (label_exists C hS i).choose_spec

theorem erase_color (C : Coloring V d) {S : Finset V} (hS : S∈cliques C) (x : S) :
    C (S.erase x.val)=some ((labels C hS).symm x) := by simpa using labels_color C hS ((labels C hS).symm x)

theorem edge_nonempty (C : Coloring V d) (ne : (cliques C).Nonempty) (i : Fin d) :
    (edges C i).Nonempty := by
  obtain ⟨S,hs⟩ := ne
  obtain ⟨x,hx,hc⟩ := ((mem_cliques C S).mp hs).2 i
  exact ⟨S.erase x,(mem_edges ..).mpr ⟨by rw [card_erase_of_mem hx,cliques_uniform C S hs],hc⟩⟩

def ratio (C : Coloring V d) : ℝ := ((cliques C).card:ℝ)^(d-1) / ∏ i : Fin d, ((edges C i).card:ℝ)

/-- The extremum ranges over finite simple colored hypergraphs with nonzero denominator. -/
def ratios (d : ℕ) : Set ℝ :=
  {r | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (C : Coloring V d),
      (∀ i, (edges C i).Nonempty) ∧ r=ratio C}

def κ (d : ℕ) := sSup (ratios d)

end
end KKEntropy.Higher
