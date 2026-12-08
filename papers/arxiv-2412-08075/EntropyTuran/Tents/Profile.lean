import EntropyTuran.Tents.Forest
import KKEntropy.Conditioning
import Mathlib.Order.Interval.Finset.Fin

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Finset (Finset V)} {k : ℕ}

/-- Projection of an ordered edge onto an actual set of positions. -/
def onPositions (E : Finset (Fin k)) (z : Ordered G k) (i : E) := Ordered.tuple z i.val

theorem onPositions_entropy (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (E : Finset (Fin k)) : nats (push P (onPositions E)) = faceEntropy P E.card := by
  have le : E.card ≤ k := by simpa using card_le_univ E
  have eq := coordinates_eq P symm (⟨Subtype.val,Subtype.val_injective⟩ : E ↪ Fin k) (faceEmbedding E le)
  exact (congrArg nats eq).trans (nats_faceLaw P symm E le)

theorem faceEntropy_zero (P : Law (Ordered G k)) : faceEntropy P 0 = 0 := by
  let J := coordinates P (Fin.castLEEmb (Nat.min_le_right 0 k))
  change nats J = 0
  have subs : Subsingleton (Fin (min 0 k) → V) := by simp; infer_instance
  have mass (x) : J.mass x = 1 := by
    have u : (univ : Finset (Fin (min 0 k) → V)) = {x} := by ext a; simp [Subsingleton.elim a x]
    simpa [u] using J.total
  simp [nats,mass,term]

theorem marginal_entropy (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (i : Fin k) :
    nats (Spectral.marginal i P) = faceEntropy P 1 := by
  have eq := nats_fibers P (fun z => Ordered.tuple z i) (onPositions {i}) (by
    intro a b
    refine ⟨fun h => funext (fun j => ?_),fun h => congrFun h ⟨i,mem_singleton_self _⟩⟩
    have e := mem_singleton.mp j.prop
    simpa [onPositions,e] using h)
  simpa only [card_singleton,Spectral.marginal] using eq.trans (onPositions_entropy P symm {i})

theorem increment_given (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (D : Finset (Fin k)) (i : Fin k) (hi : i ∉ D) :
    given P (fun z => Ordered.tuple z i) (onPositions D) = increment P (D.card+1) := by
  let E := insert i D
  have obs := nats_fibers P (fun z => (onPositions D z, Ordered.tuple z i)) (onPositions E) (by
    intro a b
    constructor
    · intro h
      funext j
      rcases mem_insert.mp j.prop with eq | d
      · simpa [onPositions,eq] using congrArg Prod.snd h
      · exact congrFun (congrArg Prod.fst h) ⟨_,d⟩
    · intro h
      exact Prod.ext (funext (fun j => congrFun h ⟨_,mem_insert_of_mem j.prop⟩))
        (congrFun h ⟨_,mem_insert_self _ _⟩))
  simp only [given, obs, onPositions_entropy P symm, E, card_insert_of_notMem hi,
    increment, Nat.add_sub_cancel]

/-- Definition 6.4, with the source's indexing from 1 to k. -/
def ratio (P : Law (Ordered G k)) (i : ℕ) :=
  exp (increment P (k+1-i) - faceEntropy P 1)

theorem ratio_source (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (i : Fin k) :
    ratio P (i.val+1) = exp (given P (fun z => Ordered.tuple z i) (onPositions (Ioi i)) -
      nats (Spectral.marginal i P)) := by
  rw [increment_given P symm _ i (by simp), marginal_entropy P symm i, Fin.card_Ioi]
  unfold ratio
  have hi := i.isLt
  rw [show k + 1 - (i.val+1) = k - 1 - i.val + 1 by omega]

theorem ratio_positive (P : Law (Ordered G k)) (i : ℕ) : 0 < ratio P i := exp_pos _

theorem ratio_last (P : Law (Ordered G k)) : ratio P k = 1 := by
  simp [ratio,increment,faceEntropy_zero]

theorem ratio_mono (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    {i j : ℕ} (lo : 1 ≤ i) (hij : i ≤ j) (hi : j ≤ k) : ratio P i ≤ ratio P j := by
  let a : Fin k := ⟨i-1,by omega⟩
  let b : Fin k := ⟨j-1,by omega⟩
  have le : a ≤ b := by change i-1 ≤ j-1; omega
  have ib : a ∉ Ioi b := by simpa using le
  have ia : a ∉ Ioi a := by simp
  have dec := KKEntropy.given_finer P (fun z => Ordered.tuple z a) (onPositions (Ioi b))
    (onPositions (Ioi a)) (by
      intro x y h
      exact funext (fun t => congrFun h ⟨t.val,mem_Ioi.mpr (lt_of_le_of_lt le (mem_Ioi.mp t.prop))⟩))
  rw [increment_given P symm _ a ia, increment_given P symm _ a ib] at dec
  simp only [Fin.card_Ioi] at dec
  have ca : k-1-a.val+1 = k+1-i := by dsimp [a]; omega
  have cb : k-1-b.val+1 = k+1-j := by dsimp [b]; omega
  rw [ca,cb] at dec
  exact exp_le_exp.mpr (sub_le_sub_right dec _)

end
end EntropyTuran.Tents
