import EntropyTuran.Tents.TwoTent

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Finset (Finset V)}

def apexView (D : Finset (Fin k)) (z : Ordered G k × V) := (onPositions D z.1,z.2)
def marked (P : Law (Ordered G k)) (D : Finset (Fin k)) (i : Fin k) :=
  push P (fun z => (onPositions D z, z.tuple i))

theorem marked_eq (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (D : Finset (Fin k))
    {i j : Fin k} (hi : i ∉ D) (hj : j ∉ D) : marked P D i = marked P D j := by
  let σ := Equiv.swap i j
  calc
    _ = marked (push P (Ordered.reindex σ)) D i := by rw [symm σ]
    _ = _ := by
      unfold marked
      rw [push_comp]
      congr 1
      funext z
      apply Prod.ext
      · funext a
        exact congrArg z.tuple (Equiv.swap_apply_of_ne_of_ne (fun e => hi (e ▸ a.prop)) (fun e => hj (e ▸ a.prop)))
      · exact congrArg z.tuple (Equiv.swap_apply_left i j)

theorem marked_drop (P : Law (Ordered G k)) {B D : Finset (Fin k)} (sub : D ⊆ B)
    (R : Law (Ordered G k × V)) (i : Fin k) (full : push R (apexView B) = marked P B i) :
    push R (apexView D) = marked P D i := by
  let f (z : (B → V) × V) := (restrict sub z.1,z.2)
  calc
    _ = push (push R (apexView B)) f := (push_comp ..).symm
    _ = _ := by rw [full,marked,push_comp]; rfl

/-- The two forests used in Lemma 7.2 have the base as a full edge and one
additional partial edge. This is the one-vertex step of their sampling. -/
theorem sample_apex (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (D : Finset (Fin k))
    (i : Fin k) (hi : i ∉ D) :
    ∃ R : Law (Ordered G k × V), push R Prod.fst = P ∧ push R (apexView D) = marked P D i ∧
      (∀ z, 0 < R.mass z → Fits G D z.1 z.2) ∧ nats R = nats P + increment P (D.card+1) := by
  have agr : push P (onPositions D) = push (marked P D i) Prod.fst := by
    rw [marked,push_comp]; rfl
  obtain ⟨R,old,view,ent⟩ := glue P (onPositions D) (marked P D i) agr
  refine ⟨R,old,view,?_,?_⟩
  · intro z hz
    have h := push_mass_pos_of R (apexView D) hz
    rw [show push R (apexView D) = marked P D i from view] at h
    obtain ⟨s,eq,_⟩ := (push_mass_pos_iff P _ _).mp h
    have apex : s.tuple i = z.2 := congrArg Prod.snd eq
    have same (j) (hj : j ∈ D) : s.tuple j = z.1.tuple j := congrFun (congrArg Prod.fst eq) ⟨j,hj⟩
    constructor
    · intro bad
      obtain ⟨j,hj,jz⟩ := mem_image.mp bad
      exact hi (s.tuple_injective ((same j hj).trans (jz.trans apex.symm)) ▸ hj)
    · refine ⟨s.1.val,s.1.prop,insert_subset ?_ ?_⟩
      · exact apex ▸ (s.2 i).prop
      · intro v hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        exact same j hj ▸ (s.2 j).prop
  · have h := increment_given P symm D i hi
    change nats (marked P D i) - nats (push P (onPositions D)) = _ at h
    linarith

theorem apex_entropy_upper (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (D : Finset (Fin k)) (i : Fin k) (hi : i ∉ D) (R : Law (Ordered G k × V))
    (base : push R Prod.fst = P) (view : push R (apexView D) = marked P D i) :
    nats R ≤ nats P + increment P (D.card+1) := by
  have finer := KKEntropy.given_finer R Prod.snd (fun z => onPositions D z.1) Prod.fst
    (fun a b eq => congrArg (onPositions D) eq)
  have obs : nats (push R (fun z => (z.1,z.2))) = nats R := nats_push_inj R _ (fun _ _ h => h)
  have marginal : push R (fun z => onPositions D z.1) = push P (onPositions D) := by
    rw [←base,push_comp]; rfl
  change nats (push R (fun z => (z.1,z.2))) - nats (push R Prod.fst) ≤
    nats (push R (apexView D)) - nats (push R (fun z => onPositions D z.1)) at finer
  rw [obs,base,view,marginal] at finer
  have h := increment_given P symm D i hi
  change nats (marked P D i) - nats (push P (onPositions D)) = _ at h
  linarith

end
end EntropyTuran.Tents
