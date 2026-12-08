import ColorfulKK.CliqueSupport
import ColorfulKK.Triangle

namespace ColorfulKK.Clique
open CliquePowers CliquePowers.Entropy EntropyTuran.Tents Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r d k : ℕ} (G : Graph V r)

theorem nats_coordinates {P : Law (G.Sample d)} (symm : G.Symmetric P)
    {I : Type*} [Fintype I] [DecidableEq I] (f : I ↪ Fin d) :
    nats (coordinates P f) = faceEntropy P (Fintype.card I) := by
  have le : Fintype.card I ≤ d := by simpa using Fintype.card_le_of_injective f f.injective
  let e : I ≃ Fin (min (Fintype.card I) d) :=
    Fintype.equivFinOfCardEq (Nat.min_eq_left le).symm
  let g := Fin.castLEEmb (Nat.min_le_right (Fintype.card I) d)
  have eq : push (coordinates P g) (fun x i => x (e i)) = coordinates P f := by
    unfold coordinates
    rw [push_comp]
    exact coordinates_eq P symm (e.toEmbedding.trans g) f
  rw [←eq]
  apply nats_push_inj
  intro x y h
  funext j
  exact (e.apply_symm_apply j) ▸ congrFun h (e.symm j)

def increment (P : Law (G.Sample d)) (k : ℕ) := faceEntropy P k - faceEntropy P (k - 1)

theorem vertex_given {P : Law (G.Sample d)} (symm : G.Symmetric P)
    (f : Fin k ↪ Fin d) (i : Fin k) :
    given (coordinates P f) (fun x => x i) (rest i) = increment G P k := by
  let I := (univ.erase i : Finset (Fin k))
  let g : I ↪ Fin d := (Function.Embedding.subtype _).trans f
  have projection : push (coordinates P f) (rest i) = coordinates P g := by
    unfold coordinates
    rw [push_comp]
    rfl
  rw [given,nats_push_inj _ _ (rest_vertex_injective i),projection,
    nats_coordinates G symm f,nats_coordinates G symm g]
  simp [increment, I]

theorem observed_vertex {P : Law (G.Sample d)} (f : Fin k ↪ Fin d) (i : Fin k) :
    push (coordinates P f) (fun x => x i) = push P (G.vertex (f i)) := by
  unfold coordinates
  rw [push_comp]
  rfl

theorem observed_pair {P : Law (G.Sample d)} (f : Fin k ↪ Fin d) (i j : Fin k) :
    push (coordinates P f) (fun x => (x i,x j)) = push P (G.pair (f i) (f j)) := by
  unfold coordinates
  rw [push_comp]
  rfl

omit [DecidableEq V] in
/-- Projecting an extension to an untouched vertex and its replacement
recovers the old pair marginal. -/
theorem resample_keep_pair {W Ω : Type*} [Fintype W] [Fintype Ω] (P : Law Ω)
    (look : Ω → W) (X : Ω → V) (readVertex : W → V) :
    push (resample P look X) (fun z => (readVertex (look z.1),z.2)) =
      push P (fun z => (readVertex (look z),X z)) := by
  have h := congrArg (fun R => push R (fun t : W × V => (readVertex t.1,t.2)))
    (resample_pair P look X)
  simpa only [push_comp, Function.comp_def] using h

omit [DecidableEq V] in
theorem vertex_keep_pair (P : Law (Tuple V k)) {i j : Fin k} (ji : j ≠ i) :
    push (vertexResample P i) (fun z => (z.1 j,z.2)) = push P (fun x => (x j,x i)) :=
  resample_keep_pair P (rest i) (fun x => x i) (fun w => w ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩⟩)

omit [DecidableEq V] in
theorem color_keep_pair (P : Law (Tuple V k)) {i j : Fin k} (ji : j ≠ i) :
    push (colorResample G P i j) (fun z => (z.1 j,z.2)) = push P (fun x => (x j,x i)) :=
  resample_keep_pair P (fun x => (rest i x,shade G i j x)) (fun x => x i)
    (fun w => w.1 ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩⟩)

end
end ColorfulKK.Clique
