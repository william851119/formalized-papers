import EntropyTuran.SpectralLaw
import EntropyTuran.Tents.Gluing
import Mathlib.Logic.Equiv.Fintype

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real Function
open scoped Classical
noncomputable section
variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U]
variable {G : Finset (Finset V)} {k : ℕ}

def restrict {E F : Finset U} (sub : E ⊆ F) (z : F → V) (i : E) : V := z ⟨i.val,sub i.prop⟩

def coordinates (P : Law (Ordered G k)) {D : Type*} [Fintype D] [DecidableEq D] (f : D ↪ Fin k) :
    Law (D → V) := push P (fun z i => Ordered.tuple z (f i))

theorem coordinates_eq (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) {D : Type*}
    [Fintype D] [DecidableEq D] (f g : D ↪ Fin k) : coordinates P f = coordinates P g := by
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  calc
    coordinates P f = coordinates (push P (Ordered.reindex σ)) f := by rw [symm σ]
    _ = coordinates P g := by
      unfold coordinates
      rw [push_comp]
      congr 1
      funext a i
      exact congrArg (Ordered.tuple a) (h i)

def faceEmbedding (E : Finset U) (le : E.card ≤ k) : E ↪ Fin k :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe E)).toEmbedding.trans (Fin.castLEEmb le)

def faceLaw (P : Law (Ordered G k)) (E : Finset U) (le : E.card ≤ k) : Law (E → V) :=
  coordinates P (faceEmbedding E le)

theorem faceLaw_project (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) {E F : Finset U}
    (sub : E ⊆ F) (le : F.card ≤ k) :
    push (faceLaw P F le) (restrict sub) = faceLaw P E ((card_le_card sub).trans le) := by
  let e : E ↪ F := ⟨fun i => ⟨i.val, sub i.prop⟩, fun _ _ h => Subtype.ext (congrArg (fun x : F => x.val) h)⟩
  change push (push P _) _ = _
  rw [push_comp]
  exact coordinates_eq P symm (e.trans (faceEmbedding F le)) (faceEmbedding E _)

/-- Entropy of a projection onto any `r` coordinates, with `r` capped by
the number of available coordinates. -/
def faceEntropy (P : Law (Ordered G k)) (r : ℕ) : ℝ :=
  nats (coordinates P (Fin.castLEEmb (Nat.min_le_right r k)))

theorem nats_faceLaw (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (E : Finset U) (le : E.card ≤ k) :
    nats (faceLaw P E le) = faceEntropy P E.card := by
  let e : E ≃ Fin (min E.card k) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe E).trans (Nat.min_eq_left le).symm)
  let f := Fin.castLEEmb (Nat.min_le_right E.card k)
  have eq : push (coordinates P f) (fun g i => g (e i)) = faceLaw P E le := by
    unfold coordinates faceLaw
    rw [push_comp]
    exact coordinates_eq P symm (e.toEmbedding.trans f) (faceEmbedding E le)
  rw [←eq]
  apply nats_push_inj
  intro x y h
  funext j
  exact (e.apply_symm_apply j) ▸ congrFun h (e.symm j)

omit [DecidableEq V] [Fintype V] in
/-- Separate the value at `v` from a map on a finite vertex set. -/
def splitVertex (S : Finset U) (v : U) (mem : v ∈ S) : (S → V) ≃ ((S.erase v → V) × V) where
  toFun z := (restrict (erase_subset v S) z,z ⟨v,mem⟩)
  invFun p i := if h : i.val = v then p.2 else p.1 ⟨i.val,mem_erase.mpr ⟨h,i.prop⟩⟩
  left_inv z := by
    funext i
    dsimp only
    split <;> rename_i h
    · exact congrArg z (Subtype.ext h.symm)
    · rfl
  right_inv := by
    rintro ⟨z,x⟩
    apply Prod.ext
    · funext i
      simp only [restrict, dif_neg (mem_erase.mp i.prop).1]
    · simp

omit [DecidableEq V] [Fintype V] in
theorem splitVertex_natural {S B : Finset U} (h : B ⊆ S) (v : U) (hv : v ∈ B)
    (p : (S.erase v → V) × V) :
    restrict h ((splitVertex S v (h hv)).symm p) =
      (splitVertex B v hv).symm (restrict (erase_subset_erase v h) p.1,p.2) := by
  funext j
  by_cases hj : j.val = v <;> simp [restrict,splitVertex,hj]

end
end EntropyTuran.Tents
